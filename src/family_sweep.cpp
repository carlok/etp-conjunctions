// SPDX-License-Identifier: Apache-2.0
// Law vectors of structured families of magmas of order 5..8 (extra refuting data for the census).
//
//   family_sweep FAMILY N THREADS OUTPREFIX [LO HI]
//
// FAMILY
//   ti     x<>y = x + f(y - x) mod N            (translation-invariant), f in Z_N^N: N^N tables
//   fg     x<>y = f(x) + g(y) mod N             f, g in Z_N^N:                     N^(2N) tables
//   affine x<>y = a x + b y + c mod N           a, b, c in Z_N:                    N^3 tables
// Parameters are numbered 0 .. count-1 (base-N digits, least significant first); LO HI restrict the range.
// Every law is evaluated exhaustively (no inference from the implication graph), so the census's
// closure check on these vectors is a real test of the evaluator.
// Output: OUTPREFIX.hex (one 147-word hex vector per distinct vector, the format of `cpu_ref eval`)
//         OUTPREFIX.tsv (N, family, parameter index, table row-major, hex) for the same vectors.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

#include "lawcore.h"

using Vec = std::array<uint32_t, NWORDS>;
struct VecHash {
  size_t operator()(const Vec &v) const { return (size_t)vec_hash(v.data()); }
};
using Map = std::unordered_map<Vec, uint64_t, VecHash>;  // vector -> smallest parameter index seen

// assignment counter: 3 bits per variable, digits < N
template <int N> static inline uint32_t nxt(uint32_t a, uint32_t nv) {
  a += 1;
  if (N < 8)
    for (uint32_t j = 0; j < nv; j++) {
      if (((a >> (3 * j)) & 7u) == (uint32_t)N) a += (8u - N) << (3 * j);
      else break;
    }
  return a;
}

// table: entry (a,b) at tab[8a+b]
template <int N> static int holds(const uint8_t *tab, uint32_t A, uint32_t B) {
  const uint32_t f = A & 0xFFu, nv = (A >> 8) & 0xFu;
  const uint32_t s0 = 3u * ((B >> 0) & 0xFu), s1 = 3u * ((B >> 4) & 0xFu), s2 = 3u * ((B >> 8) & 0xFu);
  const uint32_t s3 = 3u * ((B >> 12) & 0xFu), s4 = 3u * ((B >> 16) & 0xFu), s5 = 3u * ((B >> 20) & 0xFu);
  const uint32_t end = 1u << (3u * nv);
#define OP(a, b) ((uint32_t)tab[(((uint32_t)(a)) << 3) | ((uint32_t)(b))])
#define LEAF_0 ((asg >> s0) & 7u)
#define LEAF_1 ((asg >> s1) & 7u)
#define LEAF_2 ((asg >> s2) & 7u)
#define LEAF_3 ((asg >> s3) & 7u)
#define LEAF_4 ((asg >> s4) & 7u)
#define LEAF_5 ((asg >> s5) & 7u)
#define LEAF(j) LEAF_##j
#define LOOP(LE, RE)                                                   \
  {                                                                    \
    for (uint32_t asg = 0; asg < end; asg = nxt<N>(asg, nv))           \
      if ((LE) != (RE)) return 0;                                      \
    return 1;                                                          \
  }
  FORM_DISPATCH(f, LOOP)
#undef LOOP
#undef LEAF
#undef LEAF_0
#undef LEAF_1
#undef LEAF_2
#undef LEAF_3
#undef LEAF_4
#undef LEAF_5
#undef OP
  return 0;
}

static uint64_t ipow(uint64_t b, int e) {
  uint64_t r = 1;
  while (e--) r *= b;
  return r;
}

static int g_fam;  // 0 ti, 1 fg, 2 affine

template <int N> static void make_table(uint64_t p, uint8_t *tab) {
  memset(tab, 0, 64);
  if (g_fam == 0) {
    int f[8];
    for (int i = 0; i < N; i++) { f[i] = (int)(p % N); p /= N; }
    for (int x = 0; x < N; x++)
      for (int y = 0; y < N; y++) tab[8 * x + y] = (uint8_t)((x + f[((y - x) % N + N) % N]) % N);
  } else if (g_fam == 1) {
    int f[8], g[8];
    for (int i = 0; i < N; i++) { f[i] = (int)(p % N); p /= N; }
    for (int i = 0; i < N; i++) { g[i] = (int)(p % N); p /= N; }
    for (int x = 0; x < N; x++)
      for (int y = 0; y < N; y++) tab[8 * x + y] = (uint8_t)((f[x] + g[y]) % N);
  } else {
    int a = (int)(p % N), b = (int)((p / N) % N), c = (int)((p / N / N) % N);
    for (int x = 0; x < N; x++)
      for (int y = 0; y < N; y++) tab[8 * x + y] = (uint8_t)((a * x + b * y + c) % N);
  }
}

template <int N> static void work(uint64_t lo, uint64_t hi, Map *m) {
  uint8_t tab[64];
  Vec v;
  for (uint64_t p = lo; p < hi; p++) {
    make_table<N>(p, tab);
    v.fill(0);
    for (int i = 0; i < NLAWS; i++)
      if (holds<N>(tab, LAW_A_INIT[i], LAW_B_INIT[i])) v[i / 32] |= 1u << (i % 32);
    auto it = m->find(v);
    if (it == m->end()) m->emplace(v, p);
    else if (p < it->second) it->second = p;
  }
}

template <int N> static int run(uint64_t lo, uint64_t hi, int T, const char *pre) {
  std::vector<Map> maps(T);
  std::vector<std::thread> th;
  // interleaved blocks so threads see similar work
  const uint64_t B = 4096;
  std::vector<std::vector<std::pair<uint64_t, uint64_t>>> jobs(T);
  int k = 0;
  for (uint64_t s = lo; s < hi; s += B, k++) jobs[k % T].push_back({s, std::min(hi, s + B)});
  for (int t = 0; t < T; t++)
    th.emplace_back([&, t] {
      for (auto &j : jobs[t]) work<N>(j.first, j.second, &maps[t]);
    });
  for (auto &x : th) x.join();
  Map all;
  for (auto &m : maps)
    for (auto &kv : m) {
      auto it = all.find(kv.first);
      if (it == all.end()) all.emplace(kv.first, kv.second);
      else if (kv.second < it->second) it->second = kv.second;
    }
  std::vector<std::pair<uint64_t, Vec>> out;
  for (auto &kv : all) out.push_back({kv.second, kv.first});
  std::sort(out.begin(), out.end(), [](auto &a, auto &b) { return a.first < b.first; });
  std::string ph = std::string(pre) + ".hex", pt = std::string(pre) + ".tsv";
  FILE *fh = fopen(ph.c_str(), "w"), *ft = fopen(pt.c_str(), "w");
  const char *fn[] = {"ti", "fg", "affine"};
  for (auto &o : out) {
    char hx[NWORDS * 8 + 1];
    for (int w = 0; w < NWORDS; w++) snprintf(hx + 8 * w, 9, "%08x", o.second[w]);
    fprintf(fh, "%s\n", hx);
    uint8_t tab[64];
    make_table<N>(o.first, tab);
    fprintf(ft, "%d\t%s\t%llu\t", N, fn[g_fam], (unsigned long long)o.first);
    for (int x = 0; x < N; x++)
      for (int y = 0; y < N; y++) fprintf(ft, "%d%s", tab[8 * x + y], (x == N - 1 && y == N - 1) ? "" : " ");
    fprintf(ft, "\t%s\n", hx);
  }
  fclose(fh);
  fclose(ft);
  printf("family=%s N=%d range=[%llu,%llu) tables=%llu distinct=%zu\n", fn[g_fam], N, (unsigned long long)lo,
         (unsigned long long)hi, (unsigned long long)(hi - lo), out.size());
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 5) {
    fprintf(stderr, "usage: family_sweep ti|fg|affine N THREADS OUTPREFIX [LO HI]\n");
    return 2;
  }
  std::string fam = argv[1];
  int N = atoi(argv[2]), T = atoi(argv[3]);
  g_fam = fam == "ti" ? 0 : fam == "fg" ? 1 : fam == "affine" ? 2 : -1;
  if (g_fam < 0 || N < 2 || N > 8) { fprintf(stderr, "bad family or N\n"); return 2; }
  uint64_t cnt = g_fam == 0 ? ipow(N, N) : g_fam == 1 ? ipow(N, 2 * N) : ipow(N, 3);
  uint64_t lo = 0, hi = cnt;
  if (argc >= 7) { lo = strtoull(argv[5], 0, 10); hi = std::min(cnt, (uint64_t)strtoull(argv[6], 0, 10)); }
  switch (N) {
    case 2: return run<2>(lo, hi, T, argv[4]);
    case 3: return run<3>(lo, hi, T, argv[4]);
    case 4: return run<4>(lo, hi, T, argv[4]);
    case 5: return run<5>(lo, hi, T, argv[4]);
    case 6: return run<6>(lo, hi, T, argv[4]);
    case 7: return run<7>(lo, hi, T, argv[4]);
    default: return run<8>(lo, hi, T, argv[4]);
  }
}
