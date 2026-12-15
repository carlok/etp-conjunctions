// CPU reference for law vectors of finite magmas.
//
//   cpu_ref eval  [--generic|--both] < tables.txt   -> one hex law vector per input table
//       input lines: "n e00 e01 ... e(n-1)(n-1)"  (row-major, entry (a,b) = a ◇ b)
//       n <= 4 uses the fast core (lawcore.h); n > 4, or --generic, uses an independent
//       tree-walking evaluator; --both runs both for n <= 4 and aborts on any difference.
//   cpu_ref sweep N full|canon START END THREADS OUT.bin
//       enumerate lex indices [START, END) of N x N tables, dedupe law vectors, write OUT.bin
//   cpu_ref merge OUT.bin IN1.bin IN2.bin ...      (merge sweep files: add counts, min rep)
//   cpu_ref dump IN.bin                            (summary: D, total count)
//
// Binary sweep file: "LVEC" u32 version=1, u32 n, u32 mode(0 full,1 canon), u32 nwords,
//   u64 D, then D records { u32 vec[nwords]; u64 count; u64 rep_lex_index; }.
// License: Apache-2.0 (see LICENSE).
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

#include "lawcore.h"

static inline uint32_t LAW_A(int i) { return LAW_A_INIT[i]; }
static inline uint32_t LAW_B(int i) { return LAW_B_INIT[i]; }

using Vec = std::array<uint32_t, NWORDS>;
struct VecHash {
  size_t operator()(const Vec &v) const { return (size_t)vec_hash(v.data()); }
};
struct Entry {
  uint64_t count;
  uint64_t rep;
};
using Map = std::unordered_map<Vec, Entry, VecHash>;

template <int N> static void law_vector(uint32_t tab, Vec &v) {
  for (int w = 0; w < NWORDS; w++) {
    uint32_t word = 0;
    for (int j = 0; j < 32; j++) {
      int i = w * 32 + j;
      if (i >= NLAWS) break;
      if (law_holds<N>(tab, LAW_A(i), LAW_B(i))) word |= 1u << j;
    }
    v[w] = word;
  }
}

// ---------------- generic evaluator (any n), independent of FORM_DISPATCH ----------------
static int eval_shape(const char *sh, int &pos, int &leaf, const int *leafval, const std::vector<int> &T, int n) {
  if (sh[pos] == 'L') {
    pos++;
    return leafval[leaf++];
  }
  pos++;  // '('
  int a = eval_shape(sh, pos, leaf, leafval, T, n);
  int b = eval_shape(sh, pos, leaf, leafval, T, n);
  pos++;  // ')'
  return T[a * n + b];
}

static int generic_holds(int law, const std::vector<int> &T, int n) {
  uint32_t A = LAW_A(law), B = LAW_B(law);
  int f = A & 0xFF, nv = (A >> 8) & 0xF, nl = (A >> 12) & 0xF;
  int leafvar[6];
  for (int j = 0; j < nl; j++) leafvar[j] = (B >> (4 * j)) & 0xF;
  std::vector<int> x(nv, 0);
  while (true) {
    int lv[6];
    for (int j = 0; j < nl; j++) lv[j] = x[leafvar[j]];
    int pos = 0, leaf = 0;
    int l = eval_shape(FORM_LHS[f], pos, leaf, lv, T, n);
    pos = 0;
    int r = eval_shape(FORM_RHS[f], pos, leaf, lv, T, n);
    if (l != r) return 0;
    int k = 0;
    while (k < nv && ++x[k] == n) x[k++] = 0;
    if (k == nv) return 1;
  }
}

static void generic_vector(const std::vector<int> &T, int n, Vec &v) {
  v.fill(0);
  for (int i = 0; i < NLAWS; i++)
    if (generic_holds(i, T, n)) v[i / 32] |= 1u << (i % 32);
}

static uint32_t table_to_storage(const std::vector<int> &T, int n) {
  uint32_t s = 0;
  for (int a = 0; a < n; a++)
    for (int b = 0; b < n; b++) s |= (uint32_t)T[a * n + b] << (2 * (4 * a + b));
  return s;
}

static void print_vec(const Vec &v) {
  for (int w = 0; w < NWORDS; w++) printf("%08x", v[w]);
  printf("\n");
}

static int cmd_eval(int argc, char **argv) {
  bool generic = argc > 2 && !strcmp(argv[2], "--generic");
  bool both = argc > 2 && !strcmp(argv[2], "--both");
  int n;
  while (scanf("%d", &n) == 1) {
    std::vector<int> T(n * n);
    for (auto &e : T)
      if (scanf("%d", &e) != 1) return 2;
    Vec v, g;
    if (n <= 4 && !generic) {
      uint32_t s = table_to_storage(T, n);
      switch (n) {
        case 1: law_vector<1>(s, v); break;
        case 2: law_vector<2>(s, v); break;
        case 3: law_vector<3>(s, v); break;
        case 4: law_vector<4>(s, v); break;
      }
      if (both) {
        generic_vector(T, n, g);
        if (g != v) {
          fprintf(stderr, "MISMATCH fast vs generic\n");
          return 3;
        }
      }
    } else {
      generic_vector(T, n, v);
    }
    print_vec(v);
  }
  return 0;
}

// ---------------- sweep ----------------
static const char *MAGIC = "LVEC";

static void write_map(const char *path, const Map &m, uint32_t n, uint32_t mode) {
  FILE *f = fopen(path, "wb");
  if (!f) { perror(path); exit(1); }
  uint32_t hdr[4] = {1, n, mode, NWORDS};
  uint64_t D = m.size();
  fwrite(MAGIC, 1, 4, f);
  fwrite(hdr, 4, 4, f);
  fwrite(&D, 8, 1, f);
  // sorted by rep for determinism
  std::vector<std::pair<uint64_t, const Map::value_type *>> items;
  for (auto &kv : m) items.push_back({kv.second.rep, &kv});
  std::sort(items.begin(), items.end());
  for (auto &it : items) {
    fwrite(it.second->first.data(), 4, NWORDS, f);
    fwrite(&it.second->second.count, 8, 1, f);
    fwrite(&it.second->second.rep, 8, 1, f);
  }
  fclose(f);
}

static void read_into(const char *path, Map &m, uint32_t &n, uint32_t &mode) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(1); }
  char mg[4];
  uint32_t hdr[4];
  uint64_t D;
  if (fread(mg, 1, 4, f) != 4 || memcmp(mg, MAGIC, 4) || fread(hdr, 4, 4, f) != 4 || fread(&D, 8, 1, f) != 1) {
    fprintf(stderr, "bad file %s\n", path);
    exit(1);
  }
  if (hdr[3] != NWORDS) { fprintf(stderr, "nwords mismatch\n"); exit(1); }
  n = hdr[1];
  mode = hdr[2];
  for (uint64_t i = 0; i < D; i++) {
    Vec v;
    uint64_t c, r;
    if (fread(v.data(), 4, NWORDS, f) != NWORDS || fread(&c, 8, 1, f) != 1 || fread(&r, 8, 1, f) != 1) {
      fprintf(stderr, "truncated %s\n", path);
      exit(1);
    }
    auto it = m.find(v);
    if (it == m.end()) m.emplace(v, Entry{c, r});
    else { it->second.count += c; it->second.rep = std::min(it->second.rep, r); }
  }
  fclose(f);
}

static void make_perms(int n, std::vector<uint32_t> &perms) {
  std::vector<int> p(n);
  for (int i = 0; i < n; i++) p[i] = i;
  do {
    uint32_t P = 0;
    for (int j = 0; j < n; j++) P |= (uint32_t)p[j] << (2 * j);
    for (int j = 0; j < n; j++) P |= (uint32_t)j << (8 + 2 * p[j]);
    perms.push_back(P);
  } while (std::next_permutation(p.begin(), p.end()));  // first = identity
}

template <int N> static void sweep_range(bool canon, uint64_t lo, uint64_t hi, Map *out, uint64_t *ncanon) {
  std::vector<uint32_t> perms;
  make_perms(N, perms);
  uint32_t fact = (uint32_t)perms.size();
  Vec v;
  uint64_t nc = 0;
  for (uint64_t t = lo; t < hi; t++) {
    uint32_t s = lex_to_storage<N>(t);
    uint64_t inc = 1;
    if (canon) {
      uint32_t st = canon_stab<N>(s, perms.data(), (int)perms.size());
      if (!st) continue;
      inc = fact / st;
      nc++;
    }
    law_vector<N>(s, v);
    auto it = out->find(v);
    if (it == out->end()) out->emplace(v, Entry{inc, t});
    else { it->second.count += inc; if (t < it->second.rep) it->second.rep = t; }
  }
  *ncanon = nc;
}

static int cmd_sweep(int argc, char **argv) {
  if (argc < 8) return 2;
  int n = atoi(argv[2]);
  bool canon = !strcmp(argv[3], "canon");
  uint64_t lo = strtoull(argv[4], 0, 0), hi = strtoull(argv[5], 0, 0);
  int th = atoi(argv[6]);
  std::vector<Map> maps(th);
  std::vector<uint64_t> nc(th, 0);
  std::vector<std::thread> ts;
  uint64_t step = (hi - lo + th - 1) / th;
  for (int i = 0; i < th; i++) {
    uint64_t a = lo + i * step, b = std::min(hi, a + step);
    if (a >= b) continue;
    ts.emplace_back([=, &maps, &nc]() {
      switch (n) {
        case 1: sweep_range<1>(canon, a, b, &maps[i], &nc[i]); break;
        case 2: sweep_range<2>(canon, a, b, &maps[i], &nc[i]); break;
        case 3: sweep_range<3>(canon, a, b, &maps[i], &nc[i]); break;
        case 4: sweep_range<4>(canon, a, b, &maps[i], &nc[i]); break;
      }
    });
  }
  for (auto &t : ts) t.join();
  Map &m = maps[0];
  uint64_t ncan = nc[0];
  for (int i = 1; i < th; i++) {
    ncan += nc[i];
    for (auto &kv : maps[i]) {
      auto it = m.find(kv.first);
      if (it == m.end()) m.emplace(kv.first, kv.second);
      else { it->second.count += kv.second.count; it->second.rep = std::min(it->second.rep, kv.second.rep); }
    }
  }
  uint64_t tot = 0;
  for (auto &kv : m) tot += kv.second.count;
  printf("n=%d mode=%s range=[%llu,%llu) distinct=%zu total_count=%llu canonical_tables=%llu\n", n,
         canon ? "canon" : "full", (unsigned long long)lo, (unsigned long long)hi, m.size(),
         (unsigned long long)tot, (unsigned long long)ncan);
  write_map(argv[7], m, n, canon);
  return 0;
}

static int cmd_merge(int argc, char **argv) {
  Map m;
  uint32_t n = 0, mode = 0;
  for (int i = 3; i < argc; i++) read_into(argv[i], m, n, mode);
  uint64_t tot = 0;
  for (auto &kv : m) tot += kv.second.count;
  printf("merged distinct=%zu total_count=%llu\n", m.size(), (unsigned long long)tot);
  write_map(argv[2], m, n, mode);
  return 0;
}

static int cmd_dump(int argc, char **argv) {
  Map m;
  uint32_t n, mode;
  read_into(argv[2], m, n, mode);
  uint64_t tot = 0;
  for (auto &kv : m) tot += kv.second.count;
  printf("n=%u mode=%u distinct=%zu total_count=%llu\n", n, mode, m.size(), (unsigned long long)tot);
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: see header\n");
    return 2;
  }
  if (!strcmp(argv[1], "eval")) return cmd_eval(argc, argv);
  if (!strcmp(argv[1], "sweep")) return cmd_sweep(argc, argv);
  if (!strcmp(argv[1], "merge")) return cmd_merge(argc, argv);
  if (!strcmp(argv[1], "dump")) return cmd_dump(argc, argv);
  return 2;
}
