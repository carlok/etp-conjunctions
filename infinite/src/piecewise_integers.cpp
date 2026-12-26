// SPDX-License-Identifier: Apache-2.0
// Piecewise magmas on Z: x*y is one of 20 fixed maps, chosen by the parities of x, y and/or the sign of y-x.
// Box test only: a hit would need an exact check. On the open facts of 2026-12-26 it found none.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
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
static int MODE, K, NL, M[8];
static inline ll lib(int m, ll x, ll y) {
  switch (m) { case 0: return x; case 1: return y; case 2: return 2 * x; case 3: return 2 * y; case 4: return 2 * x + 1; case 5: return 2 * y + 1;
    case 6: return x >> 1; case 7: return y >> 1; case 8: return x + 1; case 9: return y + 1; case 10: return x - 1; case 11: return y - 1;
    case 12: return x + y; case 13: return 2 * y - x; case 14: return 2 * x - y; case 15: return 0; case 16: return -x; case 17: return -y; case 18: return y - x; default: return x - y; }
}
static inline int kap(ll x, ll y) {
  int s = x < y ? 0 : x == y ? 1 : 2;
  switch (MODE) { case 0: return (x & 1) * 2 + (y & 1); case 1: return s * 2 + (y & 1); case 2: return s * 2 + (x & 1); default: return s; }
}
static inline ll op(ll x, ll y) { return lib(M[kap(x, y)], x, y); }
static inline ll ev(const vector<signed char> &c, const ll *v) {
  ll st[8]; int k = 0;
  for (auto t : c) if (t >= 0) st[k++] = v[t]; else { ll y = st[--k]; st[k - 1] = op(st[k - 1], y); }
  return st[0];
}
static ll RND[16][8];
static bool holds(const Law &L) {
  for (int i = 0; i < 16; i++) if (ev(L.l, RND[i]) != ev(L.r, RND[i])) return false;
  int R = L.nv <= 3 ? 5 : L.nv == 4 ? 4 : 3, w = 2 * R + 1; ll tot = 1;
  for (int j = 0; j < L.nv; j++) tot *= w;
  ll v[8];
  for (ll m = 0; m < tot; m++) { ll t = m; for (int j = 0; j < L.nv; j++) { v[j] = t % w - R; t /= w; } if (ev(L.l, v) != ev(L.r, v)) return false; }
  return true;
}
int main(int argc, char **argv) {
  ifstream in(argv[1]); MODE = atoi(argv[2]); NL = atoi(argv[3]); K = MODE == 0 ? 4 : MODE == 3 ? 3 : 6;
  int nl; in >> nl; vector<Law> L(nl);
  for (auto &x : L) { string s; in >> x.id >> s; size_t k = s.find('='); map<char, int> m; x.l = comp(s.substr(0, k), m); x.r = comp(s.substr(k + 1), m); x.nv = max<int>(1, m.size()); }
  int nf; in >> nf; vector<array<int, 3>> F(nf);
  for (auto &x : F) in >> x[0] >> x[1] >> x[2];
  vector<vector<int>> by(nl); for (int i = 0; i < nf; i++) by[F[i][0]].push_back(i);
  vector<char> isA(nl, 0), done(nf, 0); for (auto &x : F) isA[x[0]] = 1;
  mt19937 g(7); for (auto &r : RND) for (auto &x : r) x = (int)(g() % 13) - 6;
  vector<signed char> val(nl); long cand = 0, hits = 0;
  ll tot = 1; for (int i = 0; i < K; i++) tot *= NL;
  for (ll c = 0; c < tot; c++) { ll t = c; for (int i = 0; i < K; i++) { M[i] = t % NL; t /= NL; } cand++;
    fill(val.begin(), val.end(), -1);
    auto H = [&](int k) { if (val[k] < 0) val[k] = holds(L[k]); return val[k] > 0; };
    for (int A = 0; A < nl; A++) if (isA[A] && H(A))
      for (int i : by[A]) if (!done[i] && H(F[i][1]) && (L[F[i][2]].id == 2 || !H(F[i][2]))) {
        done[i] = 1; hits++;
printf("%d %d %d %d", L[F[i][0]].id, L[F[i][1]].id, L[F[i][2]].id, MODE); for (int j = 0; j < K; j++) printf(" %d", M[j]); printf("\n"); fflush(stdout);
      }
  }
  fprintf(stderr, "candidates %ld hits %ld\n", cand, hits);
}
