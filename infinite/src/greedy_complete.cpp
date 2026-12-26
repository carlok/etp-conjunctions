// SPDX-License-Identifier: Apache-2.0
// Greedy completion for magma laws: an automatic search for infinite models.
//
// A partial operation is a set of atoms u*v=w. The state is
//   I : Horn clauses (body atoms => atom or equation) that every partial magma we build must satisfy. It starts with
//   the
//       laws, read as "if all inner products are defined, the last one is defined and equal to ...";
//   N : the entries that are forced when an undefined product a*b is set to a NEW element c. Each entry is a
//       configuration of old atoms (over a, b and other old elements) plus one atom that contains c;
//   J : rules of inductively defined predicates Q_i(x), used to describe infinite but regular families of entries.
// Main loop: match every clause body against old atoms and entries in all ways. The head must then hold too:
//   - it already follows from the old atoms by chasing with I, or the old atoms already define a*b: nothing to do;
//   - it contains c: it becomes a new entry;
//   - it speaks about old elements only: configuration => head is a new clause (true in every total magma).
// Large consequences are deferred while small ones are saturated (LIMB). When nothing new appears, every partial
// magma satisfying I can be extended by one more product, so the closure of a finite seed extends to a total model.
//
// Input, one problem per line:   id maxclauses maxbody maxentries ms | law ; law ; ... | goal
//   laws and goal in prefix form (E73 is x=*y*y*xy); a law may also be a Horn rule such as !abb>a=b
// Output:  id MODEL ... [clauses of I] # (entries of N) % {rules of J}     the seed is the goal with distinct sides
//          id PROVED ...   the goal follows from the laws (no proof object)      id LIM:reason ...   gave up
// Environment: WID=n widens growing families of entries once a configuration has n atoms (default 99: off).
//              IMG=0 describes the family by an inductive predicate Q (rules in J);
//              IMG=1 replaces it by "x is a product", IMG=2 by "x is any old element". These two add entries that are
//              not forced, so PROVED means nothing then; MODEL is still certified by the final closure. SHOW=1 prints
//              the state for LIM/PROVED too.
// MODEL lines are checked by verify_sim.py, verify_ext.py and, through make_cert.py, by the Lean kernel.
#include <bits/stdc++.h>
using namespace std;
typedef array<signed char, 3> At; // variable indices
struct Clause {
  int nv;
  vector<At> body;
  int kind;
  At h;
}; // kind 0: atom h ; kind 1: h[0]=h[1]
typedef array<signed char, 2> QA;
struct Entry {
  int nv;
  vector<At> cfg;
  At at;
  vector<QA> qs;
  int isq = -1;
};
struct QRule {
  int nv;
  vector<At> cfg;
  vector<QA> qs;
  QA h;
}; // vars 0=a 1=b 2=c 3.. old
static chrono::steady_clock::time_point T0;
static double TL;
static bool TO;
static inline bool late() {
  static int k = 0;
  if ((++k & 1023) == 0 && chrono::duration<double, milli>(chrono::steady_clock::now() - T0).count() > TL) TO = true;
  return TO;
}
static vector<Clause> I;
static vector<Entry> N;
static vector<QRule> J;
static int NQ = 0;
static int WID = 99, IMG = 0;
static long pendq = 0;
const int MX = 26;
struct Tab {
  int n;
  signed char t[MX][MX];
  signed char p[MX];
  unsigned q[MX];
  vector<pair<signed char, signed char>> def;
};
static int fnd(Tab &T, int x) {
  while (T.p[x] != x) x = T.p[x];
  return x;
}
static void initT(Tab &T, int n) {
  T.n = n;
  memset(T.t, -1, sizeof T.t);
  for (int i = 0; i < n; i++) T.p[i] = i;
  memset(T.q, 0, sizeof T.q);
  T.def.clear();
}
static unsigned qof(const Tab &T, int x) {
  unsigned r = 0;
  for (int i = 0; i < T.n; i++)
    if (T.q[i]) {
      int y = i;
      while (T.p[y] != y) y = T.p[y];
      if (y == x) r |= T.q[i];
    }
  return r;
}
static void rebuild(Tab &T) { // canonicalise after merges, merging conflicting products
  bool ch = true;
  while (ch) {
    ch = false;
    vector<array<int, 3>> A;
    for (auto &d : T.def) { A.push_back({d.first, d.second, T.t[(int)d.first][(int)d.second]}); }
    for (auto &x : A) T.t[x[0]][x[1]] = -1;
    T.def.clear();
    for (auto &x : A) {
      int u = fnd(T, x[0]), v = fnd(T, x[1]), w = fnd(T, x[2]);
      int z = T.t[u][v];
      if (z < 0) {
        T.t[u][v] = w;
        T.def.push_back({(signed char)u, (signed char)v});
      } else {
        z = fnd(T, z);
        if (z != w) {
          T.p[max(z, w)] = min(z, w);
          ch = true;
        }
        T.t[u][v] = fnd(T, w);
      }
    }
  }
}
static void setp(Tab &T, int u, int v, int w) {
  u = fnd(T, u);
  v = fnd(T, v);
  w = fnd(T, w);
  int z = T.t[u][v];
  if (z < 0) {
    T.t[u][v] = w;
    T.def.push_back({(signed char)u, (signed char)v});
  } else if (z != w) {
    T.p[max(z, w)] = min(z, w);
    rebuild(T);
  }
}
static void mrg(Tab &T, int u, int w) {
  u = fnd(T, u);
  w = fnd(T, w);
  if (u != w) {
    T.p[max(u, w)] = min(u, w);
    rebuild(T);
  }
}
// enumerate matches of clause body into table; callback returns true to stop
template <class F> static bool matchB(const Tab &T, const vector<At> &B, size_t i, signed char *m, F &&f) {
  if (late()) return true;
  if (i == B.size()) return f(m);
  const At &A = B[i];
  int u = m[(int)A[0]], v = m[(int)A[1]], w = m[(int)A[2]];
  if (u >= 0 && v >= 0) {
    int z = T.t[u][v];
    if (z < 0 || (w >= 0 && z != w)) return false;
    m[(int)A[2]] = z;
    if (matchB(T, B, i + 1, m, f)) return true;
    m[(int)A[2]] = w;
    return false;
  }
  for (auto &d : T.def) {
    int x = d.first, y = d.second;
    if (u >= 0 && x != u) continue;
    if (v >= 0 && y != v) continue;
    if (A[0] == A[1] && x != y) continue;
    int z = T.t[x][y];
    if (w >= 0 && z != w) continue;
    if (A[2] == A[0] && z != x) continue;
    if (A[2] == A[1] && z != y) continue;
    signed char su = m[(int)A[0]], sv = m[(int)A[1]], sw = m[(int)A[2]];
    m[(int)A[0]] = x;
    m[(int)A[1]] = y;
    m[(int)A[2]] = z;
    if (matchB(T, B, i + 1, m, f)) return true;
    m[(int)A[0]] = su;
    m[(int)A[1]] = sv;
    m[(int)A[2]] = sw;
  }
  return false;
}
// chase T under clauses (skip index); returns when closed.  stop() checked after every change
template <class S> static void chase(Tab &T, int skip, S &&stop) {
  bool ch = true;
  while (ch && !TO) {
    ch = false;
    for (size_t ci = 0; ci < I.size() && !TO; ci++) {
      if ((int)ci == skip) continue;
      const Clause &C = I[ci];
      bool again = true;
      while (again && !TO) {
        again = false;
        signed char m[MX];
        memset(m, -1, sizeof m);
        int K = 0;
        At H;
        matchB(T, C.body, 0, m, [&](signed char *m) { // head vars unbound range over all elements
          signed char mm[MX];
          memcpy(mm, m, sizeof mm);
          vector<int> fr;
          for (int k = 0; k < (C.kind ? 2 : 3); k++)
            if (mm[(int)C.h[k]] < 0 && find(fr.begin(), fr.end(), C.h[k]) == fr.end()) fr.push_back(C.h[k]);
          function<bool(size_t)> go = [&](size_t i) -> bool {
            if (i == fr.size()) {
              if (C.kind) {
                if (mm[(int)C.h[0]] != mm[(int)C.h[1]]) {
                  K = 2;
                  H = {mm[(int)C.h[0]], mm[(int)C.h[1]], 0};
                  return true;
                }
                return false;
              }
              int z = T.t[(int)mm[(int)C.h[0]]][(int)mm[(int)C.h[1]]];
              if (z != mm[(int)C.h[2]]) {
                K = 1;
                H = {mm[(int)C.h[0]], mm[(int)C.h[1]], mm[(int)C.h[2]]};
                return true;
              }
              return false;
            }
            for (int e = 0; e < T.n; e++)
              if (T.p[e] == e) {
                mm[fr[i]] = e;
                if (go(i + 1)) return true;
              }
            mm[fr[i]] = -1;
            return false;
          };
          return go(0);
        });
        if (TO) return;
        if (K == 1) {
          setp(T, H[0], H[1], H[2]);
          again = ch = true;
        } else if (K == 2) {
          mrg(T, H[0], H[1]);
          again = ch = true;
        }
        if (K && stop()) return;
      }
    }
  }
}
// chase under I and the Q rules (a=element class of 0, b = class of 1)
template <class S> static void chaseQ(Tab &T, S &&stop) {
  while (!TO) {
    chase(T, -1, stop);
    if (TO || stop()) return;
    bool ch = false;
    for (auto &Q : J) {
      bool again = true;
      while (again && !TO) {
        again = false;
        signed char m[MX];
        memset(m, -1, sizeof m);
        m[0] = fnd(T, 0);
        m[1] = fnd(T, 1);
        int hit = -1;
        matchB(T, Q.cfg, 0, m, [&](signed char *mm) { // all q atoms
          function<bool(size_t)> go = [&](size_t i) -> bool {
            if (i == Q.qs.size()) {
              int x = mm[(int)Q.h[1]];
              if (x < 0) return false;
              if (qof(T, x) >> Q.h[0] & 1) return false;
              hit = x;
              return true;
            }
            int v = Q.qs[i][1];
            if (mm[v] >= 0) return (qof(T, mm[v]) >> Q.qs[i][0] & 1) && go(i + 1);
            for (int e = 0; e < T.n; e++)
              if (T.p[e] == e && (qof(T, e) >> Q.qs[i][0] & 1)) {
                mm[v] = e;
                if (go(i + 1)) return true;
                mm[v] = -1;
              }
            return false;
          };
          return go(0);
        });
        if (TO) return;
        if (hit >= 0) {
          T.q[hit] |= 1u << Q.h[0];
          again = ch = true;
        }
      }
    }
    if (!ch) return;
  }
}
static void chaseAll(Tab &T) {
  chase(T, -1, [] { return false; });
}
static void compress(int &nv, vector<At> &body, At *h, int hn, int fixed) { // renumber vars, keep first `fixed`
  vector<int> mp(MX, -1);
  int k = 0;
  for (; k < fixed; k++) mp[k] = k;
  auto f = [&](signed char &x) {
    if (mp[(int)x] < 0) mp[(int)x] = k++;
    x = mp[(int)x];
  };
  for (auto &A : body)
    for (auto &x : A) f(x);
  for (int i = 0; i < hn; i++) f((*h)[i]);
  nv = k;
}
static void dedup(vector<At> &b) {
  vector<At> r;
  for (auto &x : b)
    if (find(r.begin(), r.end(), x) == r.end()) r.push_back(x);
  b = r;
}
// is clause derivable by chase from the others?
static bool derivable(const Clause &C, int skip) {
  if (C.nv > MX) return false;
  Tab T;
  initT(T, C.nv);
  for (auto &A : C.body) setp(T, A[0], A[1], A[2]);
  auto ok = [&] {
    if (C.kind) return fnd(T, C.h[0]) == fnd(T, C.h[1]);
    int z = T.t[fnd(T, C.h[0])][fnd(T, C.h[1])];
    return z >= 0 && fnd(T, z) == fnd(T, C.h[2]);
  };
  if (ok()) return true;
  chase(T, skip, ok);
  return ok();
}
static bool matchE(const Tab &K, const Entry &F, signed char *m) {
  return matchB(K, F.cfg, 0, m, [&](signed char *mm) {
    function<bool(size_t)> go = [&](size_t i) -> bool {
      if (i == F.qs.size()) return true;
      int v = F.qs[i][1];
      if (mm[v] >= 0) return (qof(K, mm[v]) >> F.qs[i][0] & 1) && go(i + 1);
      for (int e = 0; e < K.n; e++)
        if (K.p[e] == e && (qof(K, e) >> F.qs[i][0] & 1)) {
          mm[v] = e;
          if (go(i + 1)) return true;
          mm[v] = -1;
        }
      return false;
    };
    return go(0);
  });
}
static int MAXC, MAXB, MAXN, LIMB;
static string why;
static long deferred;
static vector<int> Cstamp;
static int stampC = 0;
static bool simplifyBody(Clause &C) { // drop atoms implied by the rest
  for (size_t i = 0; i < C.body.size();) {
    Clause D = C;
    D.body.erase(D.body.begin() + i);
    D.kind = 0;
    D.h = C.body[i]; // variables must stay bound: domain vars allowed
    if (derivable(D, -1) && !TO) {
      C.body.erase(C.body.begin() + i);
    } else
      i++;
  }
  return true;
}
static bool addClause(Clause C) {
  dedup(C.body);
  if (derivable(C, -1) || TO) return false;
  simplifyBody(C);
  if (TO) return false;
  compress(C.nv, C.body, &C.h, C.kind ? 2 : 3, 0);
  if ((int)C.body.size() > LIMB) {
    deferred++;
    return false;
  }
  I.push_back(C);
  // backward: delete clauses now redundant
  for (int i = (int)I.size() - 2; i >= 0 && !TO; i--) {
    if (derivable(I[i], i) && !TO) { I.erase(I.begin() + i); }
  }
  if ((int)I.size() > MAXC) {
    why = "clauses";
    TO = true;
  }
  return true;
}
static bool addEntry(Entry E, const Tab &K /*chased config*/,
                     const At &inst) { // subsumption: some entry maps into K giving inst
  for (auto &F : N) {
    signed char m[MX];
    memset(m, -1, sizeof m);
    m[0] = K.p[0];
    m[1] = K.p[1];
    m[2] = 2;
    bool ok = true;
    for (int k = 0; k < 3 && ok; k++) {
      int v = F.at[k], t = inst[k];
      if (v == 2) {
        if (t != 2) ok = false;
      } else {
        if (t == 2)
          ok = false;
        else if (m[v] >= 0 && m[v] != t)
          ok = false;
        else
          m[v] = t;
      }
    }
    if (!ok) continue;
    if (matchB(K, F.cfg, 0, m, [&](signed char *) { return true; }) && !TO) return false;
    if (TO) return false;
  }
  dedup(E.cfg);
  compress(E.nv, E.cfg, &E.at, 3, 3);
  if ((int)E.cfg.size() > MAXB) {
    why = "ebody";
    TO = true;
    return false;
  }
  N.push_back(E);
  if ((int)N.size() > MAXN) {
    why = "entries";
    TO = true;
  }
  return true;
}
static void simpE(Entry &E) { // drop config atoms implied by the others (a,b,c indices kept)
  for (size_t i = 0; i < E.cfg.size() && !TO;) {
    Clause D;
    D.nv = abs(E.nv);
    D.body = E.cfg;
    D.h = E.cfg[i];
    D.kind = 0;
    D.body.erase(D.body.begin() + i);
    bool occ = true; // every variable must still occur (or be a,b)
    for (int k = 0; k < 3; k++) {
      int v = D.h[k];
      if (v < 3) continue;
      bool f = false;
      for (auto &A : D.body)
        for (auto x : A)
          if (x == v) f = true;
      for (auto x : E.at)
        if (x == v) f = true;
      for (auto &q : E.qs)
        if (q[1] == v) f = true;
      if (!f) occ = false;
    }
    if (occ && derivable(D, -1) && !TO)
      E.cfg.erase(E.cfg.begin() + i);
    else
      i++;
  }
}
// one inference: clause C with every body atom old or matched to an entry
struct UF {
  signed char p[64];
  signed char old[64];
  int n;
  int f(int x) {
    while (p[x] != x) x = p[x];
    return x;
  }
  bool u(int x, int y) {
    x = f(x);
    y = f(y);
    if (x == y) return true;
    if (x == 2 || y == 2) {
      int o = (x == 2) ? y : x;
      if (old[o]) return false;
      p[o] = 2;
      return true;
    }
    if (x > y) swap(x, y);
    p[y] = x;
    old[x] |= old[y];
    return true;
  }
  bool mk(int x) {
    x = f(x);
    if (x == 2) return false;
    old[x] = 1;
    return true;
  }
  int nw() {
    p[n] = n;
    old[n] = 0;
    return n++;
  }
};
static bool changed;
static void finish(const Clause &C, UF U, int base, vector<At> cfg /*global ids*/, vector<QA> qf, bool usedNew) {
  // unresolved head vars: c or old
  for (int k = 0; k < (C.kind ? 2 : 3); k++) {
    int g = U.f(base + C.h[k]);
    if (g != 2 && !U.old[g]) {
      UF V = U;
      if (V.u(g, 2)) finish(C, V, base, cfg, qf, true);
      U.mk(g);
    }
  }
  if (!usedNew || TO) return;
  // build config over compact ids: a=0,b=1,c=2
  map<int, int> id;
  int n = 3;
  auto g = [&](int x) {
    x = U.f(x);
    if (x == 2) return 2;
    if (x == U.f(0)) return 0;
    if (x == U.f(1)) return 1;
    auto it = id.find(x);
    if (it != id.end()) return it->second;
    id[x] = n;
    return n++;
  };
  bool ab = U.f(0) == U.f(1);
  vector<At> cf;
  for (auto &A : cfg) cf.push_back({(signed char)g(A[0]), (signed char)g(A[1]), (signed char)g(A[2])});
  vector<QA> qc;
  for (auto &q : qf) qc.push_back({q[0], (signed char)g(q[1])});
  At h;
  for (int k = 0; k < 3; k++) h[k] = (C.kind && k == 2) ? 0 : g(base + C.h[k]);
  if (n > MX - 1) {
    deferred++;
    return;
  }
  dedup(cf);
  if (C.kind) {
    if (h[0] == h[1]) return;
  }
  Tab K;
  initT(K, n);
  if (ab) K.p[1] = 0;
  for (auto &A : cf) {
    for (auto &x : A)
      if (x == 2) { return; }
    setp(K, A[0], A[1], A[2]);
  }
  for (auto &q : qc) {
    if (q[1] == 2) return;
    K.q[(int)q[1]] |= 1u << q[0];
  }
  // element 2 (c) must not take part in the chase: temporarily mark it as non-element
  K.p[2] = 0; // hide: treated as merged into a (never appears in cf)
  auto stop = [&] {
    int a = fnd(K, 0), b = fnd(K, 1);
    if (K.t[a][b] >= 0) return true;
    if (C.kind) {
      if (h[0] != 2 && h[1] != 2) return fnd(K, h[0]) == fnd(K, h[1]);
      return false;
    }
    if (h[0] != 2 && h[1] != 2 && h[2] != 2) {
      int z = K.t[fnd(K, h[0])][fnd(K, h[1])];
      return z >= 0 && fnd(K, z) == fnd(K, h[2]);
    }
    return false;
  };
  if (stop()) return;
  chaseQ(K, stop);
  if (TO || stop()) return;
  auto r = [&](int x) { return x == 2 ? 2 : fnd(K, x); };
  Clause D;
  D.nv = n;
  for (auto &A : cf) D.body.push_back({(signed char)r(A[0]), (signed char)r(A[1]), (signed char)r(A[2])});
  dedup(D.body);
  At H;
  for (int k = 0; k < 3; k++) H[k] = r(h[k]);
  for (auto &q : qc) q[1] = r(q[1]);
  auto addC = [&](int kind, At hh) {
    D.kind = kind;
    D.h = hh;
    if (qc.empty()) {
      if (addClause(D)) changed = true;
      return;
    }
    pendq++; // expand each Q atom by the rules without Q premises: sound consequences that may close the case later
    vector<pair<int, vector<At>>> cur = {{n, D.body}};
    for (auto &q : qc) {
      vector<pair<int, vector<At>>> nx;
      for (auto &c : cur)
        for (auto &R : J)
          if (R.h[0] == q[0] && R.qs.empty()) {
            int nv = c.first;
            vector<int> mp(R.nv, -1);
            mp[0] = r(0);
            mp[1] = r(1);
            if (R.h[1] < 2 && mp[(int)R.h[1]] != q[1]) continue;
            mp[(int)R.h[1]] = q[1];
            auto b = c.second;
            for (auto &A : R.cfg) {
              At B;
              for (int k = 0; k < 3; k++) {
                if (mp[(int)A[k]] < 0) mp[(int)A[k]] = nv++;
                B[k] = mp[(int)A[k]];
              }
              b.push_back(B);
            }
            if (nv < MX - 2) nx.push_back({nv, b});
          }
      cur = nx;
      if (cur.size() > 20) {
        cur.clear();
        break;
      }
    }
    for (auto &c : cur) {
      Clause G = D;
      G.nv = c.first;
      G.body = c.second;
      if (addClause(G)) changed = true;
      if (TO) return;
    }
  };
  // equalities produced by the chase between config vars are themselves consequences (already derivable), fine.
  if (C.kind) {
    if (H[0] != 2 && H[1] != 2) {
      addC(1, {H[0], H[1], 0});
    } else {
      int v = H[0] == 2 ? H[1] : H[0];
      addC(0, {(signed char)r(0), (signed char)r(1), (signed char)v});
    }
    return;
  }
  if (H[0] != 2 && H[1] != 2 && H[2] != 2) {
    addC(0, H);
    return;
  }
  Entry E;
  E.nv = n;
  E.cfg = D.body;
  E.at = H;
  E.qs =
      qc; // need a,b identity inside the entry: if a=b merged, encode by replacing 1 with 0 is wrong -> keep marker
  // if u*v=c for old u,v that is already defined in K, then a*b = that value
  if (H[0] != 2 && H[1] != 2 && H[2] == 2) {
    int z = K.t[(int)H[0]][(int)H[1]];
    if (z >= 0) {
      addC(0, {(signed char)r(0), (signed char)r(1), (signed char)fnd(K, z)});
      return;
    }
  }
  if (r(0) == r(1)) { // entry valid only when a=b : keep as a special flag through nv sign
    E.nv = -n;
  }
  // subsumption against N
  for (auto &F : N) {
    if (F.nv < 0 && r(0) != r(1)) continue;
    signed char m[MX];
    memset(m, -1, sizeof m);
    m[0] = r(0);
    m[1] = r(1);
    m[2] = 2;
    bool ok = true;
    for (int k = 0; k < 3 && ok; k++) {
      int v = F.at[k], t = H[k];
      if (v == 2) {
        if (t != 2) ok = false;
      } else {
        if (t == 2)
          ok = false;
        else if (m[v] >= 0 && m[v] != t)
          ok = false;
        else
          m[v] = t;
      }
    }
    if (!ok) continue;
    bool hit = matchE(K, F, m);
    if (TO) return;
    if (hit) return;
  }
  bool dg = E.nv < 0;
  simpE(E);
  if (TO) return;
  { // renumber including q atoms
    vector<int> mp(MX, -1);
    int k = 3;
    mp[0] = 0;
    mp[1] = 1;
    mp[2] = 2;
    auto f = [&](signed char &x) {
      if (mp[(int)x] < 0) mp[(int)x] = k++;
      x = mp[(int)x];
    };
    for (auto &A : E.cfg)
      for (auto &x : A) f(x);
    for (auto &q : E.qs) f(q[1]);
    for (auto &x : E.at) f(x);
    E.nv = k;
  }
  sort(E.qs.begin(), E.qs.end());
  E.qs.erase(unique(E.qs.begin(), E.qs.end()), E.qs.end());
  auto uvar = [&](const Entry &X) {
    int v = -1;
    for (int k = 0; k < 3; k++)
      if (X.at[k] > 2) {
        if (v >= 0 && v != X.at[k]) return -2;
        v = X.at[k];
      }
    return v;
  };
  auto same = [&](const Entry &X) {
    if ((X.nv < 0) != dg) return false;
    for (int k = 0; k < 3; k++) {
      int p = X.at[k], q = E.at[k];
      if ((p > 2) != (q > 2)) return false;
      if (p <= 2 && p != q) return false;
    }
    return true;
  };
  int ux = uvar(E);
  if (ux > 2)
    for (auto &F : N)
      if (same(F) && uvar(F) > 2) {
        if (F.isq >= 0) { // common part must hold in K ; then this is a rule for the predicate
          Entry G = F;
          G.qs.clear();
          signed char m[MX];
          memset(m, -1, sizeof m);
          m[0] = r(0);
          m[1] = r(1);
          m[2] = 2;
          int fv = uvar(F), kv = -1;
          for (int k = 0; k < 3; k++)
            if (F.at[k] > 2) kv = H[k];
          m[fv] = kv;
          bool ok = matchE(K, G, m);
          if (TO) return;
          if (ok) {
            QRule Q;
            Q.nv = E.nv;
            Q.cfg = E.cfg;
            Q.qs = E.qs;
            Q.h = {(signed char)F.isq, (signed char)ux};
            if (J.size() >= 24) {
              deferred++;
              return;
            }
            J.push_back(Q);
            changed = true;
            return;
          }
        } else if ((int)E.cfg.size() >= WID && E.cfg.size() > F.cfg.size() &&
                   NQ < 8) { // does F's configuration embed into E's?
          Tab L;
          initT(L, E.nv);
          if (dg) L.p[1] = 0;
          bool bad = false;
          for (auto &A : E.cfg) setp(L, A[0], A[1], A[2]);
          for (auto &q : E.qs) L.q[(int)q[1]] |= 1u << q[0];
          L.p[2] = 0;
          signed char m[MX];
          memset(m, -1, sizeof m);
          m[0] = fnd(L, 0);
          m[1] = fnd(L, 1);
          m[2] = 2;
          int fv = uvar(F), got = -1;
          matchB(L, F.cfg, 0, m, [&](signed char *mm) {
            if (mm[fv] >= 0 && mm[fv] != ux) {
              got = mm[fv];
              return true;
            }
            return false;
          });
          if (TO) return;
          (void)bad;
          if (got >= 0 && IMG) { // widen to a definable superset instead: IMG=1 all x in the image of the operation,
                                 // IMG=2 all old x
            Entry G = F;
            vector<At> cm;
            for (auto &A : F.cfg) {
              bool has = false;
              for (auto x : A)
                if (x == fv) has = true;
              if (!has) cm.push_back(A);
            }
            int nv = abs(F.nv);
            if (IMG == 1) {
              cm.push_back({(signed char)nv, (signed char)(nv + 1), (signed char)fv});
              nv += 2;
            }
            G.cfg = cm;
            {
              vector<int> mp(MX, -1);
              int k = 3;
              mp[0] = 0;
              mp[1] = 1;
              mp[2] = 2;
              auto f = [&](signed char &x) {
                if (mp[(int)x] < 0) mp[(int)x] = k++;
                x = mp[(int)x];
              };
              for (auto &A : G.cfg)
                for (auto &x : A) f(x);
              for (auto &x : G.at) f(x);
              G.nv = k;
            }
            if (dg) G.nv = -G.nv;
            N.push_back(G);
            changed = true;
            if ((int)N.size() > MAXN) {
              why = "entries";
              TO = true;
            }
            return;
          }
          if (got >= 0) {
            QRule Q;
            Q.nv = abs(F.nv);
            Q.cfg = F.cfg;
            Q.qs = F.qs;
            Q.h = {(signed char)NQ, (signed char)fv};
            J.push_back(Q);
            Entry G = F;
            vector<At> cm;
            for (auto &A : F.cfg) {
              bool has = false;
              for (auto x : A)
                if (x == fv) has = true;
              if (!has) cm.push_back(A);
            }
            G.cfg = cm;
            vector<QA> qq;
            for (auto &q : F.qs)
              if (q[1] != fv) qq.push_back(q);
            qq.push_back({(signed char)NQ, (signed char)fv});
            G.qs = qq;
            G.isq = NQ++;
            F = G;
            changed = true;
            return;
          }
        }
      }
  if (dg) E.nv = -E.nv;
  if ((int)E.cfg.size() > LIMB) {
    deferred++;
    return;
  }
  N.push_back(E);
  changed = true;
  if ((int)N.size() > MAXN) {
    why = "entries";
    TO = true;
  }
}
static void infer(const Clause C, size_t i, UF U, int base, vector<At> cfg, vector<QA> qf, bool usedNew,
                  size_t nmax) {
  if (late()) return;
  if (i == C.body.size()) {
    finish(C, U, base, cfg, qf, usedNew);
    return;
  }
  const At &A = C.body[i];
  {
    UF V = U;
    bool ok = true;
    for (int k = 0; k < 3; k++) ok = ok && V.mk(base + A[k]);
    if (ok) {
      auto c2 = cfg;
      c2.push_back({(signed char)(base + A[0]), (signed char)(base + A[1]), (signed char)(base + A[2])});
      infer(C, i + 1, V, base, c2, qf, usedNew, nmax);
    }
  }
  for (size_t e = 0; e < nmax && e < N.size() && !TO; e++) {
    Entry E = N[e];
    UF V = U;
    bool ok = true;
    int nv = abs(E.nv);
    vector<int> mp(nv);
    mp[0] = 0;
    mp[1] = 1;
    mp[2] = 2;
    if (V.n + nv > 60) {
      why = "uf";
      TO = true;
      return;
    }
    for (int v = 3; v < nv; v++) {
      mp[v] = V.nw();
      V.old[mp[v]] = 1;
    }
    if (E.nv < 0) ok = V.u(0, 1);
    for (int k = 0; k < 3 && ok; k++) ok = V.u(base + A[k], mp[E.at[k]]);
    if (!ok) continue;
    auto c2 = cfg;
    for (auto &B : E.cfg) c2.push_back({(signed char)mp[B[0]], (signed char)mp[B[1]], (signed char)mp[B[2]]});
    auto q2 = qf;
    for (auto &q : E.qs) q2.push_back({q[0], (signed char)mp[q[1]]});
    infer(C, i + 1, V, base, c2, q2, true, nmax);
  }
}
// ---------- input
static int parseT(const string &s, size_t &p, map<char, int> &vm, vector<At> &atoms, int &nv, bool root, int &lu,
                  int &lv) {
  if (s[p] == '*') {
    p++;
    int x, y;
    int u = parseT(s, p, vm, atoms, nv, false, x, y);
    int v = parseT(s, p, vm, atoms, nv, false, x, y);
    if (root) {
      lu = u;
      lv = v;
      return -2;
    }
    for (auto &A : atoms)
      if (A[0] == u && A[1] == v) return A[2];
    int w = nv++;
    atoms.push_back({(signed char)u, (signed char)v, (signed char)w});
    return w;
  }
  char c = s[p++];
  auto it = vm.find(c);
  if (it != vm.end()) return it->second;
  lu = lv = -1;
  return vm[c] = nv++;
}
static void addHorn(const string &s) { // extra rule "!abc,dbc>a=d" or "!aab>bbb"
  Clause C;
  C.nv = 0;
  map<char, int> vm;
  auto v = [&](char c) {
    auto it = vm.find(c);
    if (it != vm.end()) return it->second;
    return vm[c] = C.nv++;
  };
  size_t g = s.find('>');
  stringstream ss(s.substr(1, g - 1));
  string t;
  while (getline(ss, t, ','))
    if (!t.empty()) {
      int a = v(t[0]), b = v(t[1]), c = v(t[2]);
      C.body.push_back({(signed char)a, (signed char)b, (signed char)c});
    }
  string h = s.substr(g + 1);
  if (h.find('=') != string::npos) {
    C.kind = 1;
    int a = v(h[0]), b = v(h[2]);
    C.h = {(signed char)a, (signed char)b, 0};
  } else {
    C.kind = 0;
    int a = v(h[0]), b = v(h[1]), c = v(h[2]);
    C.h = {(signed char)a, (signed char)b, (signed char)c};
  }
  I.push_back(C);
}
static void addLaw(const string &s) {
  if (s[0] == '!') {
    addHorn(s);
    return;
  }
  size_t e = s.find('=');
  string L = s.substr(0, e), R = s.substr(e + 1);
  for (int dir = 0; dir < 2; dir++) {
    const string &X = dir ? R : L, &Y = dir ? L : R; // head root = Y, value from X
    if (Y[0] != '*') continue;
    map<char, int> vm;
    vector<At> at;
    int nv = 0;
    size_t p = 0;
    int a, b;
    int val = parseT(X, p, vm, at, nv, false, a, b);
    p = 0;
    int u, v;
    parseT(Y, p, vm, at, nv, true, u, v);
    Clause C;
    C.nv = nv;
    C.body = at;
    C.kind = 0;
    C.h = {(signed char)u, (signed char)v, (signed char)val};
    I.push_back(C);
  }
}
static string show() {
  string o;
  auto v = [&](int x) { return string(1, "abcdefghijklmnopqrstuvwxyz"[x]); };
  for (auto &C : I) {
    o += " [";
    for (auto &A : C.body) o += v(A[0]) + v(A[1]) + v(A[2]) + ",";
    o += ">";
    if (C.kind)
      o += v(C.h[0]) + "=" + v(C.h[1]);
    else
      o += v(C.h[0]) + v(C.h[1]) + v(C.h[2]);
    o += "]";
  }
  o += " #";
  for (auto &E : N) {
    o += E.nv < 0 ? " (=:" : " (";
    for (auto &A : E.cfg) o += v(A[0]) + v(A[1]) + v(A[2]) + ",";
    for (auto &q : E.qs) o += string("Q") + char('0' + q[0]) + v(q[1]) + ",";
    o += ">";
    o += v(E.at[0]) + v(E.at[1]) + v(E.at[2]) + ")";
  }
  if (!J.empty()) {
    o += " %";
    for (auto &Q : J) {
      o += " {";
      for (auto &A : Q.cfg) o += v(A[0]) + v(A[1]) + v(A[2]) + ",";
      for (auto &q : Q.qs) o += string("Q") + char('0' + q[0]) + v(q[1]) + ",";
      o += string(">Q") + char('0' + Q.h[0]) + v(Q.h[1]) + "}";
    }
  }
  return o;
}
int main() {
  string line;
  bool sh = getenv("SHOW") != nullptr;
  if (getenv("WID")) WID = atoi(getenv("WID"));
  if (getenv("IMG")) IMG = atoi(getenv("IMG"));
  while (getline(cin, line)) {
    if (line.empty()) continue;
    size_t p1 = line.find('|'), p2 = line.find('|', p1 + 1);
    stringstream hs(line.substr(0, p1));
    string id;
    double ms;
    hs >> id >> MAXC >> MAXB >> MAXN >> ms;
    I.clear();
    N.clear();
    J.clear();
    NQ = 0;
    TO = false;
    why = "time";
    TL = ms;
    T0 = chrono::steady_clock::now();
    {
      Clause F;
      F.nv = 4;
      F.body = {{0, 1, 2}, {0, 1, 3}};
      F.kind = 1;
      F.h = {2, 3, 0};
      I.push_back(F);
    } // functionality (kept implicit in tables but needed in inferences)
    stringstream ls(line.substr(p1 + 1, p2 - p1 - 1));
    string t;
    vector<string> laws;
    while (getline(ls, t, ';')) {
      t.erase(remove(t.begin(), t.end(), ' '), t.end());
      if (!t.empty()) laws.push_back(t);
    }
    string goal = line.substr(p2 + 1);
    goal.erase(remove(goal.begin(), goal.end(), ' '), goal.end());
    Clause F = I[0];
    I.clear();
    for (auto &s : laws) addLaw(s);
    Entry E0;
    E0.nv = 3;
    E0.at = {0, 1, 2};
    N.push_back(E0);
    auto seed = [&](bool &ok) { // chase of goal's subterms: is lhs=rhs forced?
      size_t e = goal.find('=');
      string L = goal.substr(0, e), R = goal.substr(e + 1);
      map<char, int> vm;
      vector<At> at;
      int nv = 0, a, b;
      size_t p = 0;
      int l = parseT(L, p, vm, at, nv, false, a, b);
      p = 0;
      int r = parseT(R, p, vm, at, nv, false, a, b);
      Tab T;
      initT(T, nv);
      for (auto &A : at) setp(T, A[0], A[1], A[2]);
      chase(T, -1, [&] { return fnd(T, l) == fnd(T, r); });
      ok = fnd(T, l) == fnd(T, r);
    };
    string st;
    int pass = 0;
    LIMB = min(MAXB, getenv("LIM0") ? atoi(getenv("LIM0")) : 3);
    // drop entries whose configuration already defines a*b, or subsumed ones
    auto cleanN = [&] {
      for (int i = (int)N.size() - 1; i >= 1 && !TO; i--) {
        Entry E = N[i];
        if (E.isq >= 0) continue;
        int n = abs(E.nv);
        Tab K;
        initT(K, n);
        if (E.nv < 0) K.p[1] = 0;
        for (auto &A : E.cfg) setp(K, A[0], A[1], A[2]);
        for (auto &q : E.qs) K.q[(int)q[1]] |= 1u << q[0];
        K.p[2] = 0;
        auto st2 = [&] { return K.t[fnd(K, 0)][fnd(K, 1)] >= 0; };
        if (!st2()) chaseQ(K, st2);
        if (TO) return;
        bool kill = st2();
        if (!kill) {
          auto r = [&](int x) { return x == 2 ? 2 : fnd(K, x); };
          At H;
          for (int k = 0; k < 3; k++) H[k] = r(E.at[k]);
          for (size_t j = 0; j < N.size() && !kill; j++) {
            if ((int)j == i) continue;
            auto &F = N[j];
            if (F.nv < 0 && r(0) != r(1)) continue;
            signed char m[MX];
            memset(m, -1, sizeof m);
            m[0] = r(0);
            m[1] = r(1);
            m[2] = 2;
            bool ok = true;
            for (int k = 0; k < 3 && ok; k++) {
              int v = F.at[k], t = H[k];
              if (v == 2) {
                if (t != 2) ok = false;
              } else {
                if (t == 2)
                  ok = false;
                else if (m[v] >= 0 && m[v] != t)
                  ok = false;
                else
                  m[v] = t;
              }
            }
            if (!ok) continue;
            bool hit = matchE(K, F, m);
            if (TO) return;
            if (hit) kill = true;
          }
        }
        if (kill) N.erase(N.begin() + i);
      }
    };
    while (true) {
      bool pr;
      seed(pr);
      if (TO) {
        st = "LIM:" + why;
        break;
      }
      if (pr) {
        st = "PROVED";
        break;
      }
      changed = false;
      deferred = 0;
      pendq = 0;
      pass++;
      vector<Clause> cs = I;
      cs.push_back(F);
      stable_sort(cs.begin(), cs.end(),
                  [](const Clause &x, const Clause &y) { return x.body.size() < y.body.size(); });
      for (auto &C : cs) {
        UF U;
        U.n = 0;
        for (int i = 0; i < 3; i++) { U.nw(); }
        U.old[0] = U.old[1] = 1;
        int base = 3;
        for (int i = 0; i < C.nv; i++) U.nw();
        size_t n0 = I.size();
        infer(C, 0, U, base, {}, {}, false, N.size());
        if (TO) break;
        if (changed && I.size() != n0) break;
      }
      if (TO) {
        st = "LIM:" + why;
        break;
      }
      if (changed) {
        cleanN();
        continue;
      }
      if (pendq) {
        st = "LIM:q";
        break;
      }
      if (deferred) {
        if (LIMB >= MAXB) {
          st = "LIM:body";
          break;
        }
        LIMB++;
        continue;
      }
      seed(pr);
      st = pr ? "PROVED" : TO ? "LIM:" + why : "MODEL";
      break;
    }
    cout << id << " " << st << " I=" << I.size() << " N=" << N.size() << " pass=" << pass
         << " ms=" << (int)chrono::duration<double, milli>(chrono::steady_clock::now() - T0).count();
    if (sh || st == "MODEL") cout << show();
    cout << endl;
  }
}
