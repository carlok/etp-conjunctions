// SPDX-License-Identifier: Apache-2.0
// Greedy construction of a translation-invariant magma x*y = x.f(x^-1 y) on a free group (AB=1: free abelian group).
// A simulation: f is a finite partial map on reduced words; a new value is a fresh generator; values forced by the
// laws are added until nothing changes. It reports what happened, it proves nothing.
#include <bits/stdc++.h>
using namespace std;
typedef vector<short> W;
static int AB = 0, IDEM = 0;  // IDEM (environment): with a seed, start from f(1) = 1, that is x*x = x
static W canon(const W &r) {
  if (!AB) return r;
  map<int, int> c;
  for (short x : r) c[abs(x)] += x > 0 ? 1 : -1;
  W o;
  for (auto &p : c) for (int i = 0; i < abs(p.second); i++) o.push_back(p.second > 0 ? p.first : -p.first);
  return o;
}
static W mul(const W &a, const W &b) {
  W r = a;
  if (AB) { r.insert(r.end(), b.begin(), b.end()); return canon(r); }
  size_t i = 0;
  while (i < b.size() && !r.empty() && r.back() == -b[i]) { r.pop_back(); i++; }
  r.insert(r.end(), b.begin() + i, b.end());
  return r;
}
static W inv(const W &a) { W r(a.rbegin(), a.rend()); for (auto &x : r) x = -x; return canon(r); }
struct Node { int v, l, r; };
static vector<Node> NO;
static int parseT(const string &s, size_t &p, map<char, int> &m) {
  if (s[p] == '*') { p++; int l = parseT(s, p, m); int r = parseT(s, p, m); NO.push_back({-1, l, r}); return NO.size() - 1; }
  if (!m.count(s[p])) { int k = m.size(); m[s[p]] = k; }
  NO.push_back({m[s[p]], -1, -1}); p++; return NO.size() - 1;
}
struct Law { int id, L, R, nv; };
struct Val { int a; W w; };  // a<0: the word w; a>=0: (variable a, still free) . w
static map<W, W> F, forced;
static vector<pair<W, W>> FV;
static Val B[8];
static long work, WMAX, ncmp;
static int status, REC = 1;  // 1 contradiction, 2 rigid, 3 work limit, 4 cascade
static vector<W> wants; static set<W> wset;
static void want(const W &u) { if (REC && wset.insert(u).second) wants.push_back(u); }
static Val norm(Val v) { while (v.a >= 0) { const Val &b = B[v.a]; if (b.a == v.a) break; v.w = mul(b.w, v.w); v.a = b.a; } return v; }
typedef function<void(const Val &)> K;
static void app(Val p, Val q, const K &k) {
  if (status) return;
  if (++work > WMAX) { status = 3; return; }
  if (p.a == q.a) {
    W u = mul(inv(p.w), q.w); auto it = F.find(u);
    if (it == F.end()) { want(u); return; }
    k(Val{p.a, mul(p.w, it->second)}); return;
  }
  if (p.a < 0) { int z = q.a; Val sv = B[z]; W gi = inv(q.w);
    for (auto &e : FV) { B[z] = Val{-1, mul(mul(p.w, e.first), gi)}; k(Val{-1, mul(p.w, e.second)}); if (status) break; }
    B[z] = sv; return; }
  if (q.a < 0) { int y = p.a; Val sv = B[y]; W gi = inv(p.w);
    for (auto &e : FV) { W qd = mul(q.w, inv(e.first)); B[y] = Val{-1, mul(qd, gi)}; k(Val{-1, mul(qd, e.second)}); if (status) break; }
    B[y] = sv; return; }
  int y = p.a, z = q.a; Val sv = B[z]; W gi = inv(q.w);
  for (auto &e : FV) { B[z] = Val{y, mul(mul(p.w, e.first), gi)}; k(Val{y, mul(p.w, e.second)}); if (status) break; }
  B[z] = sv;
}
static void ev(int n, const K &k) {
  if (status) return;
  const Node &x = NO[n];
  if (x.v >= 0) { k(norm(Val{x.v, W()})); return; }
  int r = x.r;
  ev(x.l, [&, r](const Val &p) { Val pc = p; ev(r, [&](const Val &q) { app(norm(pc), norm(q), k); }); });
}
static void resetB() { for (int i = 0; i < 8; i++) B[i] = Val{i, W()}; B[0] = Val{-1, W()}; }
static void full(const Law &L) {
  resetB();
  ev(L.L, [&](const Val &a) { Val ac = a; ev(L.R, [&](const Val &b) { Val x = norm(ac), y = norm(b); ncmp++; if (x.a != y.a || x.w != y.w) status = 1; }); });
}
static void force(int O, int T) {  // the value of T's top product is forced when everything else is defined
  resetB(); const Node t = NO[T];
  ev(O, [&](const Val &a) { Val ac = a; ev(t.l, [&](const Val &p) { Val pc = p; ev(t.r, [&](const Val &q) {
    Val A = norm(ac), P = norm(pc), Q = norm(q);
    if (A.a >= 0) return;
    if (P.a >= 0 || Q.a >= 0) { status = 2; return; }
    W u = mul(inv(P.w), Q.w); if (F.count(u)) return;
    W v = mul(inv(P.w), A.w); auto it = forced.find(u);
    if (it == forced.end()) forced[u] = v; else if (it->second != v) status = 1; }); }); });
}
static int sweep(const vector<const Law *> &Ls) {
  for (const Law *L : Ls) {
    work = 0; full(*L); if (status) return status;
    if (NO[L->R].v < 0) { work = 0; force(L->L, L->R); if (status) return status; }
    if (NO[L->L].v < 0) { work = 0; force(L->R, L->L); if (status) return status; }
  }
  return 0;
}
int main(int argc, char **argv) {
  if (getenv("IDEM")) IDEM = atoi(getenv("IDEM"));
  ifstream in(argv[1]); int NSTEP = atoi(argv[2]); size_t MAXD = atoi(argv[3]); WMAX = atol(argv[4]); AB = atoi(argv[5]); int VEC = argc > 6 ? atoi(argv[6]) : 0; int SEED = argc > 7 ? atoi(argv[7]) : 0; mt19937 rng(SEED);
  int nl; in >> nl; vector<Law> L(nl);
  for (auto &x : L) { string s; in >> x.id >> s; size_t k = s.find('='); map<char, int> m; size_t p = 0; string a = s.substr(0, k), b = s.substr(k + 1); x.L = parseT(a, p, m); p = 0; x.R = parseT(b, p, m); x.nv = m.size(); }
  int nf; in >> nf;
  for (int i = 0; i < nf; i++) {
    int a, b, c; in >> a >> b >> c;
    vector<const Law *> Ls = {&L[a], &L[b]};
    F.clear(); wants.clear(); wset.clear(); status = 0; REC = 1; int ngen = 0, step = 0;
    for (;; step++) {
      for (;;) {
        forced.clear(); FV.assign(F.begin(), F.end());
        if (sweep(Ls)) break;
        if (forced.empty()) break;
        for (auto &e : forced) F[e.first] = e.second;
        if (F.size() > MAXD) { status = 4; break; }
      }
      if (status || step == NSTEP) break;
      W g; bool got = false;
      if (SEED && step == 0) { g = W(); got = true; }  // the identity first: it carries the instances with equal variables
      if (SEED && step % 2 == 1) {  // an arbitrary argument: a product of two or three words already in play
        vector<W> pool; for (auto &e : F) { pool.push_back(e.first); pool.push_back(e.second); pool.push_back(inv(e.first)); pool.push_back(inv(e.second)); }
        for (int t = 0; t < 30 && !got && !pool.empty(); t++) {
          g = pool[rng() % pool.size()];                                    // half the time a single word: a value, an inverse
          if (rng() % 2) { g = mul(g, pool[rng() % pool.size()]); if (rng() % 3 == 0) g = mul(g, pool[rng() % pool.size()]); }
          if (!F.count(g)) got = true; }
      }
      if (!got) for (auto &u : wants) if (!F.count(u)) { g = u; got = true; break; }
      if (!got) g = W{(short)++ngen};
      if (SEED && step == 0 && IDEM) F[g] = W(); else F[g] = W{(short)++ngen};
    }
    printf("%d %d %d %s steps=%d D=%zu", L[a].id, L[b].id, L[c].id, status == 0 ? "SURVIVES" : status == 1 ? "CONTRA" : status == 2 ? "RIGID" : status == 3 ? "WORK" : "CASCADE", step, F.size());
    if (status == 0 && VEC) {
      REC = 0; FV.assign(F.begin(), F.end()); printf(" |");
      long wm = WMAX; WMAX = VEC;
      for (auto &T : L) { status = 0; work = 0; ncmp = 0; full(T); if (status == 0 && ncmp > 0) printf(" %d", T.id); }
      WMAX = wm; status = 0;
    }
    if (status == 0 && argc > 8) { printf(" F:"); for (auto &e : F) { printf(" "); for (short x : e.first) printf("%d.", x); printf(">"); for (short x : e.second) printf("%d.", x); } }
    printf("\n"); fflush(stdout);
  }
}
