// GPU sweep: law vectors of all n x n tables (full enumeration, no canonicalisation).
//
//   sweep_gpu N LO HI LOG2CAP OUTPREFIX
//
// Enumerates lex indices [LO, HI) of N x N tables (N = 2, 3, 4), computes the 4694-bit law
// vector of each table (exhaustive over assignments, early exit per law), and deduplicates on
// the GPU in an open-addressing hash table keyed by the 64-bit hash of the vector, with full
// vector comparison on every hash match. Each distinct vector keeps its count and its smallest
// lex index. When the table passes 60% load it is written to OUTPREFIX.partK.bin and cleared
// (host-side spill); merge the parts with `cpu_ref merge`.
// Output format: as cpu_ref (LVEC v1, mode 0 = full).
// License: Apache-2.0 (see LICENSE).
#include <cuda_runtime.h>

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <vector>

#define LAW_CONST static const
#include "lawcore.h"

#define CK(x)                                                                                    \
  do {                                                                                           \
    cudaError_t e_ = (x);                                                                        \
    if (e_ != cudaSuccess) {                                                                     \
      fprintf(stderr, "CUDA error %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__);  \
      exit(1);                                                                                   \
    }                                                                                            \
  } while (0)

__constant__ uint32_t cA[NLAWS];
__constant__ uint32_t cB[NLAWS];

struct HT {
  unsigned long long *keys;    // 0 = empty, else vector hash (odd)
  unsigned int *ready;         // 1 once vecs[slot] is written
  unsigned long long *counts;
  unsigned long long *reps;    // smallest lex index
  uint32_t *vecs;              // capacity * NWORDS
  unsigned long long mask;
  unsigned int *nused;
  unsigned int *overflow;
};

__device__ __forceinline__ void ht_insert(const HT &t, const uint32_t *v, uint64_t h, uint64_t rep) {
  uint64_t slot = h & t.mask;
  for (uint64_t probe = 0; probe <= t.mask; probe++) {
    unsigned long long old = atomicCAS(&t.keys[slot], 0ull, (unsigned long long)h);
    if (old == 0ull) {
      uint32_t *dst = t.vecs + slot * NWORDS;
      for (int w = 0; w < NWORDS; w++) __stcg(dst + w, v[w]);
      __threadfence();
      atomicExch(&t.ready[slot], 1u);
      atomicAdd(t.nused, 1u);
      atomicAdd(&t.counts[slot], 1ull);
      atomicMin(&t.reps[slot], (unsigned long long)rep);
      return;
    }
    if (old == (unsigned long long)h) {
      while (__ldcg(&t.ready[slot]) == 0u) __nanosleep(64);
      __threadfence();
      const uint32_t *src = t.vecs + slot * NWORDS;
      bool eq = true;
      for (int w = 0; w < NWORDS; w++)
        if (__ldcg(src + w) != v[w]) { eq = false; break; }
      if (eq) {
        atomicAdd(&t.counts[slot], 1ull);
        atomicMin(&t.reps[slot], (unsigned long long)rep);
        return;
      }
    }
    slot = (slot + 1) & t.mask;
  }
  atomicExch(t.overflow, 1u);
}

template <int N>
__global__ void __launch_bounds__(128) k_sweep(uint64_t base, uint32_t count, HT t) {
  uint32_t idx = blockIdx.x * blockDim.x + threadIdx.x;
  if (idx >= count) return;
  const uint64_t lex = base + idx;
  const uint32_t tab = (N == 4) ? lex4_to_storage((uint32_t)lex) : lex_to_storage<N>(lex);
  uint32_t v[NWORDS];
#pragma unroll 1
  for (int w = 0; w < NWORDS; w++) {
    uint32_t word = 0;
#pragma unroll 1
    for (int j = 0; j < 32; j++) {
      const int i = w * 32 + j;
      if (i >= NLAWS) break;
      if (law_holds<N>(tab, cA[i], cB[i])) word |= 1u << j;
    }
    v[w] = word;
  }
  ht_insert(t, v, vec_hash(v), lex);
}

__global__ void k_compact(HT t, unsigned long long cap, uint32_t *ovec, unsigned long long *ocnt,
                          unsigned long long *orep, unsigned int *pos) {
  unsigned long long s = blockIdx.x * (unsigned long long)blockDim.x + threadIdx.x;
  if (s >= cap || t.keys[s] == 0ull) return;
  unsigned int p = atomicAdd(pos, 1u);
  for (int w = 0; w < NWORDS; w++) ovec[(unsigned long long)p * NWORDS + w] = t.vecs[s * NWORDS + w];
  ocnt[p] = t.counts[s];
  orep[p] = t.reps[s];
}

static void ht_clear(HT &t, unsigned long long cap) {
  CK(cudaMemset(t.keys, 0, cap * 8));
  CK(cudaMemset(t.ready, 0, cap * 4));
  CK(cudaMemset(t.counts, 0, cap * 8));
  CK(cudaMemset(t.reps, 0xFF, cap * 8));
  CK(cudaMemset(t.nused, 0, 4));
  CK(cudaMemset(t.overflow, 0, 4));
}

static void spill(HT &t, unsigned long long cap, uint32_t n, const std::string &path, uint32_t *dvec,
                  unsigned long long *dcnt, unsigned long long *drep, unsigned int *dpos, uint64_t &tot_out) {
  unsigned int nused;
  CK(cudaMemcpy(&nused, t.nused, 4, cudaMemcpyDeviceToHost));
  CK(cudaMemset(dpos, 0, 4));
  k_compact<<<(unsigned)((cap + 255) / 256), 256>>>(t, cap, dvec, dcnt, drep, dpos);
  CK(cudaGetLastError());
  CK(cudaDeviceSynchronize());
  unsigned int got;
  CK(cudaMemcpy(&got, dpos, 4, cudaMemcpyDeviceToHost));
  if (got != nused) { fprintf(stderr, "compact mismatch %u vs %u\n", got, nused); exit(1); }
  std::vector<uint32_t> hv((size_t)got * NWORDS);
  std::vector<unsigned long long> hc(got), hr(got);
  CK(cudaMemcpy(hv.data(), dvec, (size_t)got * NWORDS * 4, cudaMemcpyDeviceToHost));
  CK(cudaMemcpy(hc.data(), dcnt, (size_t)got * 8, cudaMemcpyDeviceToHost));
  CK(cudaMemcpy(hr.data(), drep, (size_t)got * 8, cudaMemcpyDeviceToHost));
  std::vector<uint32_t> ord(got);
  std::iota(ord.begin(), ord.end(), 0u);
  std::sort(ord.begin(), ord.end(), [&](uint32_t a, uint32_t b) { return hr[a] < hr[b]; });
  FILE *f = fopen(path.c_str(), "wb");
  if (!f) { perror(path.c_str()); exit(1); }
  uint32_t hdr[4] = {1, n, 0, NWORDS};
  uint64_t D = got;
  fwrite("LVEC", 1, 4, f);
  fwrite(hdr, 4, 4, f);
  fwrite(&D, 8, 1, f);
  for (uint32_t i : ord) {
    fwrite(&hv[(size_t)i * NWORDS], 4, NWORDS, f);
    fwrite(&hc[i], 8, 1, f);
    fwrite(&hr[i], 8, 1, f);
    tot_out += hc[i];
  }
  fclose(f);
  printf("spill %s distinct=%u\n", path.c_str(), got);
  fflush(stdout);
  ht_clear(t, cap);
}

int main(int argc, char **argv) {
  if (argc < 6) {
    fprintf(stderr, "usage: sweep_gpu N LO HI LOG2CAP OUTPREFIX\n");
    return 2;
  }
  const int n = atoi(argv[1]);
  const uint64_t lo = strtoull(argv[2], 0, 0), hi = strtoull(argv[3], 0, 0);
  const int lg = atoi(argv[4]);
  const std::string prefix = argv[5];
  const unsigned long long cap = 1ull << lg;
  const unsigned long long spill_at = cap * 6 / 10;

  cudaDeviceProp prop;
  CK(cudaGetDeviceProperties(&prop, 0));
  printf("device %s sm_%d%d, %d SMs, %.1f GiB\n", prop.name, prop.major, prop.minor, prop.multiProcessorCount,
         prop.totalGlobalMem / 1073741824.0);
  CK(cudaMemcpyToSymbol(cA, LAW_A_INIT, sizeof(uint32_t) * NLAWS));
  CK(cudaMemcpyToSymbol(cB, LAW_B_INIT, sizeof(uint32_t) * NLAWS));

  HT t;
  t.mask = cap - 1;
  CK(cudaMalloc(&t.keys, cap * 8));
  CK(cudaMalloc(&t.ready, cap * 4));
  CK(cudaMalloc(&t.counts, cap * 8));
  CK(cudaMalloc(&t.reps, cap * 8));
  CK(cudaMalloc(&t.vecs, cap * NWORDS * 4));
  CK(cudaMalloc(&t.nused, 4));
  CK(cudaMalloc(&t.overflow, 4));
  uint32_t *dvec;
  unsigned long long *dcnt, *drep;
  unsigned int *dpos;
  CK(cudaMalloc(&dvec, cap * NWORDS * 4));  // compaction buffer (<= cap entries)
  CK(cudaMalloc(&dcnt, cap * 8));
  CK(cudaMalloc(&drep, cap * 8));
  CK(cudaMalloc(&dpos, 4));
  ht_clear(t, cap);

  const char *ce = getenv("SWEEP_CHUNK_LOG2");
  const uint64_t CHUNK = 1ull << (ce ? atoi(ce) : 24);
  int part = 0;
  uint64_t tot_out = 0;
  auto t0 = std::chrono::steady_clock::now();
  double kernel_s = 0;
  cudaEvent_t e0, e1;
  CK(cudaEventCreate(&e0));
  CK(cudaEventCreate(&e1));
  for (uint64_t b = lo; b < hi; b += CHUNK) {
    uint32_t cnt = (uint32_t)std::min<uint64_t>(CHUNK, hi - b);
    CK(cudaEventRecord(e0));
    switch (n) {
      case 2: k_sweep<2><<<(cnt + 127) / 128, 128>>>(b, cnt, t); break;
      case 3: k_sweep<3><<<(cnt + 127) / 128, 128>>>(b, cnt, t); break;
      case 4: k_sweep<4><<<(cnt + 127) / 128, 128>>>(b, cnt, t); break;
      default: fprintf(stderr, "N must be 2..4\n"); return 2;
    }
    CK(cudaGetLastError());
    CK(cudaEventRecord(e1));
    CK(cudaEventSynchronize(e1));
    float ms;
    CK(cudaEventElapsedTime(&ms, e0, e1));
    kernel_s += ms / 1000.0;
    unsigned int nused, ovf;
    CK(cudaMemcpy(&nused, t.nused, 4, cudaMemcpyDeviceToHost));
    CK(cudaMemcpy(&ovf, t.overflow, 4, cudaMemcpyDeviceToHost));
    if (ovf) { fprintf(stderr, "hash table overflow\n"); return 1; }
    double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("chunk lo=%llu cnt=%u kernel=%.3fs rate=%.3e tables/s used=%u wall=%.1fs\n", (unsigned long long)b, cnt,
           ms / 1000.0, cnt / (ms / 1000.0), nused, wall);
    fflush(stdout);
    if (nused > spill_at) spill(t, cap, n, prefix + ".part" + std::to_string(part++) + ".bin", dvec, dcnt, drep, dpos, tot_out);
  }
  spill(t, cap, n, prefix + ".part" + std::to_string(part++) + ".bin", dvec, dcnt, drep, dpos, tot_out);
  double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  printf("DONE n=%d range=[%llu,%llu) tables=%llu counted=%llu parts=%d kernel_s=%.3f wall_s=%.1f rate=%.4e\n", n,
         (unsigned long long)lo, (unsigned long long)hi, (unsigned long long)(hi - lo), (unsigned long long)tot_out,
         part, kernel_s, wall, (hi - lo) / kernel_s);
  return (tot_out == hi - lo) ? 0 : 1;
}
