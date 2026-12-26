// SPDX-License-Identifier: Apache-2.0
// Translation-invariant magmas x*y = x.f(x^-1 y) on the group Z_m x| Z_r, (a,b)(c,d)=(a+k^b c, b+d). DFS over f.
#include <bits/stdc++.h>
using namespace std;
struct Law { int id; vector<signed char> l, r; int nv; };
static vector<signed char> comp(const string &s, map<char, int> &m) {
  vector<signed char> o;
  function<size_t(size_t)> go = [&](size_t p) -> size_t {
    if (s[p] == '*') { p = go(p + 1); p = go(p); o.push_back(-1); return p; }
    if (!m.count(s[p])) { int k = m.size(); m[s[p]] = k; }
    o.push_back(m[s[p]]); return p + 1;
  };
  go(0); return o;
}
static int n, MUL[64][64], LDIV[64][64], f[64], need;
static long work, W;
static inline int ev(const vector<signed char> &c, const int *v) {
  int st[8], k = 0;
  for (auto t : c)
    if (t >= 0) st[k++] = v[t];
    else { int y = st[--k], x = st[k - 1]; int d = LDIV[x][y]; int fv = f[d]; if (fv < 0) { need = d; return -1; } st[k - 1] = MUL[x][fv]; }
  return st[0];
}
static int chk(const Law &L, int &first) { // 0: a defined instance fails
  int v[8] = {0}; long tot = 1;
  for (int j = 1; j < L.nv; j++) tot *= n;
  work += tot;
  for (long m = 0; m < tot; m++) {
    long t = m;
    for (int j = 1; j < L.nv; j++) { v[j] = t % n; t /= n; }
    int a = ev(L.l, v); if (a < 0) { if (first < 0) first = need; continue; }
    int b = ev(L.r, v); if (b < 0) { if (first < 0) first = need; continue; }
    if (a != b) return 0;
  }
  return 1;
}
static const Law *A, *B, *C;
static bool dfs() {
  if (work > W) return false;
  int first = -1;
  if (!chk(*A, first)) return false;
  if (!chk(*B, first)) return false;
  if (first < 0) {
    if (!C) return true;
    if (!chk(*C, first)) return true;
    if (first < 0) return false;
  }
  int cell = first;
  for (int val = 0; val < n; val++) { f[cell] = val; if (dfs()) return true; if (work > W) break; }
  f[cell] = -1; return false;
}
int main(int argc, char **argv) {
  ifstream in(argv[1]); W = atol(argv[2]);
  int nl; in >> nl; vector<Law> L(nl);
  for (auto &x : L) { string s; in >> x.id >> s; size_t k = s.find('='); map<char, int> m; x.l = comp(s.substr(0, k), m); x.r = comp(s.substr(k + 1), m); x.nv = max<int>(1, m.size()); }
  int nf; in >> nf; vector<array<int, 3>> F(nf);
  for (auto &x : F) in >> x[0] >> x[1] >> x[2];
  vector<char> done(nf, 0);
  for (int g = 3; g + 2 < argc; g += 3) {
    int m = atoi(argv[g]), r = atoi(argv[g + 1]), k = atoi(argv[g + 2]); n = m * r;
    vector<int> kp(r, 1); for (int i = 1; i < r; i++) kp[i] = kp[i - 1] * k % m;
    for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) { int a = x % m, b = x / m, c = y % m, d = y / m; int z = (a + kp[b] * c) % m + m * ((b + d) % r); MUL[x][y] = z; LDIV[x][z] = y; }
    int hits = 0, lim = 0;
    for (int i = 0; i < nf; i++) {
      if (done[i]) continue;
      A = &L[F[i][0]]; B = &L[F[i][1]]; C = L[F[i][2]].id == 2 ? nullptr : &L[F[i][2]];
      fill(f, f + 64, -1); work = 0;
      if (dfs()) {
        done[i] = 1; hits++;
        printf("%d %d %d %d %d %d ", A->id, B->id, L[F[i][2]].id, m, r, k);
        for (int d = 0; d < n; d++) printf("%d%c", f[d] < 0 ? 0 : f[d], d + 1 < n ? ',' : '\n');
        fflush(stdout);
      } else if (work > W) lim++;
    }
    fprintf(stderr, "group %d %d %d: hits %d, limit %d\n", m, r, k, hits, lim);
  }
}
