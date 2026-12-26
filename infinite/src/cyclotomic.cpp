// SPDX-License-Identifier: Apache-2.0
// Cyclotomic magmas x*y = x + c[i]*(y-x) on F_q (q prime), i = index class of y-x modulo e. Prints refuted facts.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned short u16;
struct Law {
  int id;
  vector<signed char> l, r;
  int nv;
};
static vector<signed char> comp(const string &s, map<char, int> &m) { // postfix: var index or -1
  vector<signed char> o;
  function<size_t(size_t)> go = [&](size_t p) -> size_t {
    if (s[p] == '*') {
      p = go(p + 1);
      p = go(p);
      o.push_back(-1);
      return p;
    }
    if (!m.count(s[p])) {
      int k = m.size();
      m[s[p]] = k;
    }
    o.push_back(m[s[p]]);
    return p + 1;
  };
  go(0);
  return o;
}
static int q;
static int f[4096]; // f[t]=c*t ; x*y=x+f[y-x]
static inline int ev(const vector<signed char> &c, const int *v) {
  int st[8], n = 0;
  for (auto t : c)
    if (t >= 0)
      st[n++] = v[t];
    else {
      int y = st[--n], x = st[n - 1];
      int d = y - x;
      if (d < 0) d += q;
      int z = x + f[d];
      if (z >= q) z -= q;
      st[n - 1] = z;
    }
  return st[0];
}
int main(int argc, char **argv) {
  ifstream in(argv[1]);
  int e = atoi(argv[2]), q0 = atoi(argv[3]), q1 = atoi(argv[4]);
  int nl;
  in >> nl;
  vector<Law> L(nl);
  for (auto &x : L) {
    string s;
    in >> x.id >> s;
    size_t k = s.find('=');
    map<char, int> m;
    x.l = comp(s.substr(0, k), m);
    x.r = comp(s.substr(k + 1), m);
    x.nv = m.size();
  }
  int nf;
  in >> nf;
  vector<array<int, 3>> F(nf);
  for (auto &x : F) in >> x[0] >> x[1] >> x[2];
  vector<vector<pair<int, int>>> by(nl);
  vector<char> done(nf, 0);
  for (int i = 0; i < nf; i++) by[F[i][0]].push_back({F[i][1], i});
  vector<int> As;
  for (int i = 0; i < nl; i++)
    if (!by[i].empty()) As.push_back(i);
  int C2 = -1;
  for (int i = 0; i < nl; i++)
    if (L[i].id == 2) C2 = i;
  vector<signed char> val(nl);
  for (q = q0; q <= q1; q++) {
    bool pr = q > 2;
    for (int d = 2; d * d <= q; d++)
      if (q % d == 0) pr = false;
    if (!pr || (q - 1) % e) continue;
    int g = 2;
    for (;; g++) {
      int o = 1;
      long t = g;
      while (t != 1) {
        t = t * g % q;
        o++;
      }
      if (o == q - 1) break;
    }
    vector<int> cl(q);
    vector<int> rep(e);
    {
      long t = 1;
      for (int i = 0; i < q - 1; i++) {
        cl[t] = i % e;
        if (i < e) rep[i] = t;
        t = t * g % q;
      }
    }
    auto holds = [&](int k) -> bool {
      const Law &W = L[k];
      int v[8] = {0};
      if (W.nv < 2) return true;
      auto T = [&] { return ev(W.l, v) == ev(W.r, v); };
      int n = W.nv;
      for (int i = 0; i < e; i++) {
        v[0] = 0;
        v[1] = rep[i];
        if (n == 2) {
          if (!T()) return false;
          continue;
        }
        if (n == 3) {
          for (int z = 0; z < q; z++) {
            v[2] = z;
            if (!T()) return false;
          }
          continue;
        }
        if (n == 4) {
          for (int z = 0; z < q; z++)
            for (int w = 0; w < q; w++) {
              v[2] = z;
              v[3] = w;
              if (!T()) return false;
            }
          continue;
        } // more variables: full scan with early exit
        long tot = 1;
        for (int j = 2; j < n; j++) tot *= q;
        if (tot > 50000000) return false;
        for (long m = 0; m < tot; m++) {
          long t = m;
          for (int j = 2; j < n; j++) {
            v[j] = t % q;
            t /= q;
          }
          if (!T()) return false;
        }
      }
      if (n >= 3) {
        v[0] = v[1] = 0;
        for (int i = 0; i < e; i++) {
          v[2] = rep[i];
          if (n == 3) {
            if (!T()) return false;
          } else {
            long tot = 1;
            for (int j = 3; j < n; j++) tot *= q;
            for (long m = 0; m < tot; m++) {
              long t = m;
              for (int j = 3; j < n; j++) {
                v[j] = t % q;
                t /= q;
              }
              if (!T()) return false;
            }
          }
        }
        if (n >= 4) {
          v[0] = v[1] = v[2] = 0;
          for (int i = 0; i < e; i++) {
            v[3] = rep[i];
            if (!T()) return false;
          }
        }
      }
      return true;
    };
    long N = 1;
    for (int i = 0; i < e; i++) N *= q;
    vector<int> c(e);
    for (long m = 0; m < N; m++) {
      long t = m;
      bool eq = true;
      for (int i = 0; i < e; i++) {
        c[i] = t % q;
        t /= q;
        if (c[i] != c[0]) eq = false;
      }
      if (eq) continue;
      f[0] = 0;
      for (int d = 1; d < q; d++) f[d] = c[cl[d]] * d % q;
      fill(val.begin(), val.end(), -1);
      auto H = [&](int k) {
        if (val[k] < 0) val[k] = holds(k);
        return val[k] > 0;
      };
      for (int A : As)
        if (H(A))
          for (auto &p : by[A])
            if (!done[p.second] && H(p.first) && (F[p.second][2] == C2 || !H(F[p.second][2]))) {
              done[p.second] = 1;
              auto &x = F[p.second];
              printf("%d %d %d q=%d e=%d g=%d c=", L[x[0]].id, L[x[1]].id, L[x[2]].id, q, e, g);
              for (int i = 0; i < e; i++) printf("%d%c", c[i], i + 1 < e ? ',' : '\n');
            }
    }
    fflush(stdout);
  }
  int n = 0;
  for (char d : done) n += d;
  fprintf(stderr, "e=%d q=%d..%d refuted %d of %d\n", e, q0, q1, n, nf);
}
// usage: cyclotomic FACTS e qmin qmax ; FACTS as written by cyclotomic_check.py --input
