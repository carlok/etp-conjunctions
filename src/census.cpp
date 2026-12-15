// Census of conjunctions A ∧ B of ETP laws, guessed from finite magmas.
//
//   census META ROWS_OUT PAIRS_OUT [--vec FILE.bin]... [--hex FILE.txt]...
//
// META (data/census_meta.txt): K; the K representative law ids; the class index of every law
// 1..4694; then K lines listing the classes implied by each class (ETP's true graph).
// Inputs: law vectors as LVEC files (cpu_ref / sweep_gpu output) or hex lines (cpu_ref eval).
//
// Checks on every input vector (all must hold, else the run aborts):
//   (1) laws of one ETP class have the same bit;
//   (2) the vector is closed under ETP's true implications.
// Then, for every incomparable pair of classes {A,B}:
//   S        = vectors satisfying A and B (n >= 2 only; the 1-element magma satisfies everything)
//   G(A,B)   = classes true on all of S
//   Em(A,B)  = G(A,B) minus classes implied by A or by B
//   strongest members of Em under ETP's graph.
// PAIRS_OUT: one line per pair with Em nonempty:
//   repA repB |S| collapse |Em| strongest-rep-ids(comma)
// collapse = 1 if S is empty (guess A ∧ B ⊨ E2).
// ROWS_OUT: per input vector source, row counts and the distribution of class bits per row.
// --frontier=PATH (must be the last argument): descend from every strongest fact to base facts,
//   lines "repA repB repC support flags covered" (see the comment at the descent below).
// License: Apache-2.0.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

static const int NL = 4694, NW = 147;
static const int KW = 23;  // 23*64 = 1472 >= 1415
using Row = std::array<uint64_t, KW>;
struct RowHash {
  size_t operator()(const Row &r) const {
    uint64_t h = 0x9E3779B97F4A7C15ull;
    for (auto w : r) { h ^= w; h *= 0xFF51AFD7ED558CCDull; h ^= h >> 31; }
    return h;
  }
};

static int K;
static std::vector<int> reps, cls;                 // reps[k] law id; cls[law-1] class index
static std::vector<Row> up;                         // up[k] = classes implied by k (incl. k)
static inline bool tb(const Row &r, int k) { return (r[k >> 6] >> (k & 63)) & 1; }
static inline void sb(Row &r, int k) { r[k >> 6] |= 1ull << (k & 63); }

static void read_meta(const char *p) {
  FILE *f = fopen(p, "r");
  if (!f || fscanf(f, "%d", &K) != 1) { fprintf(stderr, "meta\n"); exit(1); }
  reps.resize(K); cls.resize(NL); up.assign(K, Row{});
  for (auto &r : reps) if (fscanf(f, "%d", &r) != 1) exit(1);
  for (auto &c : cls) if (fscanf(f, "%d", &c) != 1) exit(1);
  char line[1 << 16];
  if (!fgets(line, sizeof line, f)) exit(1);  // rest of line
  for (int k = 0; k < K; k++) {
    if (!fgets(line, sizeof line, f)) { fprintf(stderr, "meta up %d\n", k); exit(1); }
    char *s = line, *e;
    while (true) { long v = strtol(s, &e, 10); if (e == s) break; sb(up[k], (int)v); s = e; }
  }
  fclose(f);
}

static uint64_t bad_class = 0, bad_closure = 0;
static Row project(const uint32_t *v) {
  Row r{};
  for (int k = 0; k < K; k++)
    if ((v[(reps[k] - 1) >> 5] >> ((reps[k] - 1) & 31)) & 1) sb(r, k);
  for (int i = 0; i < NL; i++) {
    bool b = (v[i >> 5] >> (i & 31)) & 1;
    if (b != tb(r, cls[i])) bad_class++;
  }
  for (int k = 0; k < K; k++)
    if (tb(r, k))
      for (int w = 0; w < KW; w++)
        if (up[k][w] & ~r[w]) { bad_closure++; break; }
  return r;
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage\n"); return 2; }
  read_meta(argv[1]);
  FILE *ro = fopen(argv[2], "w");
  std::unordered_set<Row, RowHash> rows;
  Row allk{};
  for (int k = 0; k < K; k++) sb(allk, k);
  for (int a = 4; a + 1 < argc; a += 2) {
    std::string kind = argv[a];
    const char *path = argv[a + 1];
    uint64_t nin = 0, nnew = 0, b0 = bad_class, b1 = bad_closure;
    if (kind == "--vec") {
      FILE *f = fopen(path, "rb");
      char mg[4]; uint32_t hdr[4]; uint64_t D;
      if (!f || fread(mg, 1, 4, f) != 4 || fread(hdr, 4, 4, f) != 4 || fread(&D, 8, 1, f) != 1) { fprintf(stderr, "bad %s\n", path); return 1; }
      std::vector<uint32_t> v(NW); uint64_t cr[2];
      for (uint64_t i = 0; i < D; i++) {
        if (fread(v.data(), 4, NW, f) != (size_t)NW || fread(cr, 8, 2, f) != 2) { fprintf(stderr, "trunc\n"); return 1; }
        Row r = project(v.data());
        nin++;
        if (r != allk && rows.insert(r).second) nnew++;
      }
      fclose(f);
    } else {
      FILE *f = fopen(path, "r");
      char buf[2048];
      std::vector<uint32_t> v(NW);
      while (f && fscanf(f, "%1200s", buf) == 1) {
        if (strlen(buf) != NW * 8) { fprintf(stderr, "bad hex line\n"); return 1; }
        for (int w = 0; w < NW; w++) { char t[9]; memcpy(t, buf + 8 * w, 8); t[8] = 0; v[w] = (uint32_t)strtoul(t, 0, 16); }
        Row r = project(v.data());
        nin++;
        if (r != allk && rows.insert(r).second) nnew++;
      }
      if (f) fclose(f);
    }
    fprintf(ro, "source %s vectors=%llu new_rows=%llu class_inconsistent_bits=%llu closure_violations=%llu\n", path,
            (unsigned long long)nin, (unsigned long long)nnew, (unsigned long long)(bad_class - b0),
            (unsigned long long)(bad_closure - b1));
  }
  std::vector<Row> R(rows.begin(), rows.end());
  rows.clear();
  // distribution of class bits per row
  std::vector<uint64_t> hist(K + 1, 0);
  std::vector<std::vector<int>> T(R.size());
  uint64_t work = 0;
  for (size_t i = 0; i < R.size(); i++) {
    for (int k = 0; k < K; k++) if (tb(R[i], k)) T[i].push_back(k);
    hist[T[i].size()]++;
    work += (uint64_t)T[i].size() * T[i].size() / 2;
  }
  fprintf(ro, "rows=%zu pair_work=%llu\n", R.size(), (unsigned long long)work);
  for (int t = 0; t <= K; t++) if (hist[t]) fprintf(ro, "classes_true=%d rows=%llu\n", t, (unsigned long long)hist[t]);
  fprintf(ro, "TOTAL class_inconsistent_bits=%llu closure_violations=%llu\n", (unsigned long long)bad_class,
          (unsigned long long)bad_closure);
  fclose(ro);
  if (bad_class || bad_closure) { fprintf(stderr, "consistency checks FAILED\n"); return 1; }
  // pair accumulation: NG[a,b] |= ~row for a<b both true in row
  const size_t NP = (size_t)K * (K - 1) / 2;
  std::vector<Row> NG(NP, Row{});
  std::vector<uint32_t> SUP(NP, 0);
  auto pidx = [&](int a, int b) { return (size_t)a * (2 * K - a - 1) / 2 + (b - a - 1); };
  for (size_t i = 0; i < R.size(); i++) {
    const auto &t = T[i];
    Row nr;
    for (int w = 0; w < KW; w++) nr[w] = ~R[i][w];
    for (size_t x = 0; x < t.size(); x++)
      for (size_t y = x + 1; y < t.size(); y++) {
        size_t p = pidx(t[x], t[y]);
        Row &g = NG[p];
        for (int w = 0; w < KW; w++) g[w] |= nr[w];
        SUP[p]++;
      }
  }
  FILE *po = fopen(argv[3], "w");
  uint64_t ninc = 0, nem = 0, ncol = 0;
  for (int a = 0; a < K; a++)
    for (int b = a + 1; b < K; b++) {
      if (tb(up[a], b) || tb(up[b], a)) continue;  // comparable
      ninc++;
      size_t p = pidx(a, b);
      Row em;
      bool any = false;
      for (int w = 0; w < KW; w++) {
        em[w] = ~NG[p][w] & allk[w] & ~up[a][w] & ~up[b][w];
        any |= em[w] != 0;
      }
      if (!any) continue;
      nem++;
      bool collapse = SUP[p] == 0;
      ncol += collapse;
      std::vector<int> E, S;
      for (int k = 0; k < K; k++) if (tb(em, k)) E.push_back(k);
      for (int c : E) {
        bool dominated = false;
        for (int d : E) if (d != c && tb(up[d], c)) { dominated = true; break; }
        if (!dominated) S.push_back(c);
      }
      fprintf(po, "%d %d %u %d %zu ", reps[a], reps[b], SUP[p], collapse ? 1 : 0, E.size());
      for (size_t j = 0; j < S.size(); j++) fprintf(po, "%s%d", j ? "," : "", reps[S[j]]);
      fprintf(po, "\n");
    }
  fclose(po);
  printf("rows=%zu incomparable_pairs=%llu pairs_with_emergent=%llu collapse_pairs=%llu\n", R.size(),
         (unsigned long long)ninc, (unsigned long long)nem, (unsigned long long)ncol);
  if (argc < 5 || strncmp(argv[argc - 1], "--frontier=", 11)) return 0;

  // ---------------- base facts (--frontier=PATH) ----------------
  // P_C = incomparable pairs {A,B} with C in G(A,B), C not implied by A or by B.
  // A one-step weakening of (A,B,C) replaces A (or B) by A' with A => A' an immediate (Hasse cover)
  // ETP implication; if (A',B) is still an incomparable pair in P_C, a proof of (A',B,C) proves (A,B,C).
  const char *fpath = argv[argc - 1] + 11;
  // single-law guesses G1(A): classes true in every row containing A
  std::vector<Row> NG1(K, Row{});
  for (size_t i = 0; i < R.size(); i++)
    for (int k : T[i])
      for (int w = 0; w < KW; w++) NG1[k][w] |= ~R[i][w];
  // Hasse covers: A' strictly implied by A with nothing strictly between
  std::vector<std::vector<int>> cov(K);
  for (int a = 0; a < K; a++)
    for (int b = 0; b < K; b++) {
      if (b == a || !tb(up[a], b) || tb(up[b], a)) continue;
      bool direct = true;
      for (int m = 0; m < K && direct; m++)
        if (m != a && m != b && tb(up[a], m) && tb(up[m], b) && !tb(up[m], a) && !tb(up[b], m)) direct = false;
      if (direct) cov[a].push_back(b);
    }
  // transpose G to per-class bitsets over pair indices
  std::vector<std::vector<uint64_t>> Gt(K, std::vector<uint64_t>((NP + 63) / 64, 0));
  for (size_t p = 0; p < NP; p++)
    for (int w = 0; w < KW; w++) {
      uint64_t g = ~NG[p][w];
      while (g) {
        int bit = __builtin_ctzll(g);
        g &= g - 1;
        int k = w * 64 + bit;
        if (k < K) Gt[k][p >> 6] |= 1ull << (p & 63);
      }
    }
  NG.clear(); NG.shrink_to_fit();
  auto incomp = [&](int a, int b) { return a != b && !tb(up[a], b) && !tb(up[b], a); };
  auto inP = [&](int C, int a, int b) {
    if (a > b) std::swap(a, b);
    if (!incomp(a, b) || tb(up[a], C) || tb(up[b], C)) return false;
    size_t p = pidx(a, b);
    return ((Gt[C][p >> 6] >> (p & 63)) & 1) != 0;
  };
  // Descent: from every strongest fact (A,B,C) follow one-step weakenings inside P_C (first cover
  // that keeps C) until none applies. The end points ("base facts") cover every strongest fact:
  // a proof of the base fact proves each fact above it. Output: repA repB repC support flags covered
  std::vector<int> k_of(NL + 1, -1);
  for (int k = 0; k < K; k++) k_of[reps[k]] = k;
  std::unordered_map<uint64_t, uint32_t> base;  // key (a,b,C) -> number of strongest facts covered
  uint64_t nstrong = 0, steps = 0;
  {
    FILE *pi = fopen(argv[3], "r");
    // optional: CENSUS_DESCENT_MAP=PATH writes "repA repB repC baseA baseB" for every strongest fact
    const char *mp = getenv("CENSUS_DESCENT_MAP");
    FILE *fm = mp ? fopen(mp, "w") : nullptr;
    int ra, rb, col; unsigned s; size_t ne; static char lst[1 << 16];
    while (fscanf(pi, "%d %d %u %d %zu %65535s", &ra, &rb, &s, &col, &ne, lst) == 6) {
      std::vector<int> cs;
      char *q = lst;
      while (*q) { char *e; long v = strtol(q, &e, 10); if (e == q) break; cs.push_back(k_of[v]); q = (*e == ',') ? e + 1 : e; }
      for (int C : cs) {
        nstrong++;
        int a = k_of[ra], b = k_of[rb];
        if (!inP(C, a, b)) { fprintf(stderr, "strongest fact not in P_C?\n"); return 1; }
        bool moved = true;
        while (moved) {
          moved = false;
          for (int a2 : cov[a]) if (inP(C, a2, b)) { a = a2; moved = true; break; }
          if (!moved) for (int b2 : cov[b]) if (inP(C, a, b2)) { b = b2; moved = true; break; }
          if (moved) steps++;
        }
        if (a > b) std::swap(a, b);
        base[((uint64_t)a << 32) | ((uint64_t)b << 16) | (uint64_t)C]++;
        if (fm) fprintf(fm, "%d %d %d %d %d\n", ra, rb, reps[C], reps[a], reps[b]);
      }
    }
    fclose(pi);
    if (fm) fclose(fm);
  }
  FILE *fo = fopen(fpath, "w");
  uint64_t nfront = 0, nmemb = 0, nC = 0;
  std::vector<std::pair<uint64_t, uint32_t>> bl(base.begin(), base.end());
  std::sort(bl.begin(), bl.end());
  for (auto &kv : bl) {
    int a = (int)(kv.first >> 32), b = (int)((kv.first >> 16) & 0xFFFF), C = (int)(kv.first & 0xFFFF);
    int flags = (tb(NG1[a], C) ? 0 : 1) | (tb(NG1[b], C) ? 0 : 2);  // bit set: C not refuted by finite data for A (resp. B) alone
    fprintf(fo, "%d %d %d %u %d %u\n", reps[a], reps[b], reps[C], SUP[pidx(a, b)], flags, kv.second);
    nfront++;
  }
  nmemb = nstrong; nC = steps;
  fclose(fo);
  printf("descent: weakening_steps=%llu strongest_facts=%llu base_facts=%llu\n", (unsigned long long)nC,
         (unsigned long long)nmemb, (unsigned long long)nfront);
  return 0;
}
