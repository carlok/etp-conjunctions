// SPDX-License-Identifier: Apache-2.0
// Order-piecewise linear magmas on Z: x*y = a_s x + b_s y + c_s, s = sign(y-x). Box test only; hits need an exact check.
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
static ll P[3][3];
static inline ll op(ll x, ll y) { int s = x < y ? 0 : x == y ? 1 : 2; return P[s][0] * x + P[s][1] * y + P[s][2]; }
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
  ifstream in(argv[1]); int lo = atoi(argv[2]), hi = atoi(argv[3]), cm = atoi(argv[4]);
  int nl; in >> nl; vector<Law> L(nl);
  for (auto &x : L) { string s; in >> x.id >> s; size_t k = s.find('='); map<char, int> m; x.l = comp(s.substr(0, k), m); x.r = comp(s.substr(k + 1), m); x.nv = max<int>(1, m.size()); }
  int nf; in >> nf; vector<array<int, 3>> F(nf);
  for (auto &x : F) in >> x[0] >> x[1] >> x[2];
  vector<vector<int>> by(nl); for (int i = 0; i < nf; i++) by[F[i][0]].push_back(i);
  vector<char> isA(nl, 0), done(nf, 0); for (auto &x : F) isA[x[0]] = 1;
  mt19937 g(7); for (auto &r : RND) for (auto &x : r) x = (int)(g() % 13) - 6;
  vector<signed char> val(nl); long cand = 0, hits = 0;
  int &a0 = lo; (void)a0;
  for (ll p0 = lo; p0 <= hi; p0++) for (ll p1 = lo; p1 <= hi; p1++) for (ll p2 = -cm; p2 <= cm; p2++)
  for (ll q0 = lo; q0 <= hi; q0++) for (ll q1 = lo; q1 <= hi; q1++) for (ll q2 = -cm; q2 <= cm; q2++)
  for (ll e = lo; e <= hi; e++) for (ll c0 = -cm; c0 <= cm; c0++) {
    P[0][0] = p0; P[0][1] = p1; P[0][2] = p2; P[2][0] = q0; P[2][1] = q1; P[2][2] = q2; P[1][0] = e; P[1][1] = 0; P[1][2] = c0; cand++;
    fill(val.begin(), val.end(), -1);
    auto H = [&](int k) { if (val[k] < 0) val[k] = holds(L[k]); return val[k] > 0; };
    for (int A = 0; A < nl; A++) if (isA[A] && H(A))
      for (int i : by[A]) if (!done[i] && H(F[i][1]) && (L[F[i][2]].id == 2 || !H(F[i][2]))) {
        done[i] = 1; hits++;
        printf("%d %d %d %lld %lld %lld %lld %lld %lld %lld %lld\n", L[F[i][0]].id, L[F[i][1]].id, L[F[i][2]].id, p0, p1, p2, e, c0, q0, q1, q2); fflush(stdout);
      }
  }
  fprintf(stderr, "candidates %ld hits %ld\n", cand, hits);
}
