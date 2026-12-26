// SPDX-License-Identifier: Apache-2.0
// Non-commutative Groebner bases in F_p<a,b[,c..]> , words as strings. Line protocol on stdin:
//   id p wa,wb,.. swap maxdeg maxgb maxms | rel ; rel ; ... | target ; target ...
// rel = "c*word,c*word"  with '1' for the empty word.
// out: id status ngb maxdeg dim | target normal forms (Z / N)
#include <bits/stdc++.h>
using namespace std;
typedef string W;
typedef long long ll;
static int P;
static int wt[8];
static int rk[8];
struct Cmp {
  bool operator()(const W &x, const W &y) const { // x<y
    int a = 0, b = 0;
    for (char c : x) a += wt[c - 'a'];
    for (char c : y) b += wt[c - 'a'];
    if (a != b) return a < b;
    if (x.size() != y.size()) return x.size() < y.size();
    for (size_t i = 0; i < x.size(); i++)
      if (x[i] != y[i]) return rk[x[i] - 'a'] < rk[y[i] - 'a'];
    return false;
  }
};
typedef map<W, int, Cmp> Pl;
static int inv(int a) {
  ll r = 1, b = a, e = P - 2;
  while (e) {
    if (e & 1) r = r * b % P;
    b = b * b % P;
    e >>= 1;
  }
  return r;
}
static void add(Pl &f, const W &w, int c) {
  c %= P;
  if (c < 0) c += P;
  if (!c) return;
  auto it = f.find(w);
  if (it == f.end())
    f[w] = c;
  else {
    it->second = (it->second + c) % P;
    if (!it->second) f.erase(it);
  }
}
struct G {
  W lm;
  vector<pair<W, int>> tail;
  bool alive;
};
static vector<G> B;
static unordered_map<W, int> idx;
static set<int> lens;
static bool findred(const W &w, int &pos, int &g) {
  int n = w.size();
  for (int L : lens) {
    if (L > n) break;
    for (int i = 0; i + L <= n; i++) {
      auto it = idx.find(w.substr(i, L));
      if (it != idx.end()) {
        pos = i;
        g = it->second;
        return true;
      }
    }
  }
  return false;
}
static chrono::steady_clock::time_point T0;
static double TL;
static bool timeout() {
  return chrono::duration<double, milli>(chrono::steady_clock::now() - T0).count() > TL;
}
static bool TO;
static size_t MAXTERMS = 20000;
static Pl reduce(Pl f) {
  Pl r;
  int k = 0;
  while (!f.empty()) {
    if ((++k & 255) == 0 && timeout()) {
      TO = true;
      return r;
    }
    auto it = prev(f.end());
    W w = it->first;
    int c = it->second;
    f.erase(it);
    int pos, g;
    if (findred(w, pos, g)) {
      W l = w.substr(0, pos), rr = w.substr(pos + B[g].lm.size());
      for (auto &t : B[g].tail) add(f, l + t.first + rr, (ll)c * t.second % P);
      if (f.size() > MAXTERMS) {
        TO = true;
        return r;
      }
    } else
      r[w] = c;
  }
  return r;
}
static void monic(Pl &f) {
  int c = inv(prev(f.end())->second);
  for (auto &t : f) t.second = (ll)t.second * c % P;
}
struct Ob {
  int deg;
  int i, j, ov;
  bool operator<(const Ob &o) const { return deg > o.deg; }
};
static Pl parse(const string &s) {
  Pl f;
  stringstream ss(s);
  string t;
  while (getline(ss, t, ',')) {
    size_t k = t.find('*');
    int c = stoi(t.substr(0, k));
    string w = t.substr(k + 1);
    while (!w.empty() && isspace(w.back())) w.pop_back();
    if (w == "1") w = "";
    add(f, w, c);
  }
  return f;
}
int main() {
  string line;
  ios::sync_with_stdio(false);
  int NL = 2;
  while (getline(cin, line)) {
    if (line.empty()) continue;
    size_t p1 = line.find('|'), p2 = line.find('|', p1 + 1);
    stringstream hs(line.substr(0, p1));
    string id, ws;
    int sw, maxdeg, maxgb;
    double ms;
    hs >> id >> P >> ws >> sw >> maxdeg >> maxgb >> ms;
    {
      stringstream w2(ws);
      string t;
      NL = 0;
      while (getline(w2, t, ',')) wt[NL++] = stoi(t);
    }
    for (int i = 0; i < NL; i++) rk[i] = sw ? NL - 1 - i : i;
    auto split = [&](const string &s) {
      vector<Pl> v;
      stringstream ss(s);
      string t;
      while (getline(ss, t, ';')) {
        bool e = true;
        for (char c : t)
          if (!isspace(c)) e = false;
        if (e) continue;
        size_t a = t.find_first_not_of(' ');
        v.push_back(parse(t.substr(a)));
      }
      return v;
    };
    vector<Pl> rel = split(line.substr(p1 + 1, p2 == string::npos ? string::npos : p2 - p1 - 1)), tg;
    if (p2 != string::npos) tg = split(line.substr(p2 + 1));
    T0 = chrono::steady_clock::now();
    TL = ms;
    TO = false;
    B.clear();
    idx.clear();
    lens.clear();
    priority_queue<Ob> q;
    bool one = false, trunc = false;
    deque<Pl> todo(rel.begin(), rel.end());
    int alive = 0;
    map<int, int> lc;
    auto insert = [&](Pl f) { // f reduced, nonzero
      monic(f);
      W lm = prev(f.end())->first;
      if (lm.empty()) {
        one = true;
        return;
      }
      // remove elements whose lm contains lm
      for (size_t i = 0; i < B.size(); i++)
        if (B[i].alive && B[i].lm.size() >= lm.size() && B[i].lm.find(lm) != string::npos) {
          B[i].alive = false;
          alive--;
          idx.erase(B[i].lm);
          if (--lc[B[i].lm.size()] == 0) lens.erase(B[i].lm.size());
          Pl h;
          h[B[i].lm] = 1;
          for (auto &t : B[i].tail) add(h, t.first, P - t.second);
          todo.push_back(h);
        }
      G g;
      g.lm = lm;
      g.alive = true;
      for (auto &t : f)
        if (t.first != lm) g.tail.push_back({t.first, (P - t.second) % P});
      B.push_back(g);
      alive++;
      int n = B.size() - 1;
      idx[lm] = n;
      lens.insert(lm.size());
      lc[lm.size()]++;
      for (int i = 0; i <= n; i++)
        if (B[i].alive) {
          const W &u = B[i].lm;
          int m = min(u.size(), lm.size());
          for (int k = 1; k < m || (k == m && false); k++) {
            if (u.compare(u.size() - k, k, lm, 0, k) == 0) q.push({(int)(u.size() + lm.size() - k), i, n, k});
            if (i != n && lm.compare(lm.size() - k, k, u, 0, k) == 0)
              q.push({(int)(u.size() + lm.size() - k), n, i, k});
          }
        }
    };
    while (!one && !TO) {
      if (timeout()) {
        TO = true;
        break;
      }
      if (alive > maxgb) {
        trunc = true;
        break;
      }
      if (!todo.empty()) { // smallest leading word first
        size_t b = 0;
        Cmp cmp;
        for (size_t i = 1; i < todo.size(); i++)
          if (!todo[i].empty() && (todo[b].empty() || cmp(prev(todo[i].end())->first, prev(todo[b].end())->first)))
            b = i;
        Pl f = todo[b];
        todo.erase(todo.begin() + b);
        f = reduce(f);
        if (TO) break;
        if (!f.empty()) insert(f);
        continue;
      }
      if (q.empty()) break;
      Ob o = q.top();
      q.pop();
      if (!B[o.i].alive || !B[o.j].alive) continue;
      if (o.deg > maxdeg) {
        trunc = true;
        break;
      }
      const W u = B[o.i].lm, v = B[o.j].lm;
      Pl f;
      W suf = v.substr(o.ov), pre = u.substr(0, u.size() - o.ov);
      for (auto &t : B[o.i].tail) add(f, t.first + suf, t.second);
      for (auto &t : B[o.j].tail) add(f, pre + t.first, P - t.second);
      f = reduce(f);
      if (TO) break;
      if (!f.empty()) insert(f);
    }
    string st = one ? "ONE" : (TO || trunc) ? "LIM" : "FIN";
    int md = 0;
    for (auto &g : B)
      if (g.alive) md = max(md, (int)g.lm.size());
    string dim = "-";
    if (st == "FIN") { // count normal words via automaton: BFS up to length 2*md+..; infinite if some normal word
                       // reaches length bound (Ufnarovski)
      // states: normal words of length md-1 (or shorter); infinite iff cycle
      int L = max(md - 1, 0);
      vector<W> cur = {""};
      ll tot = 1;
      bool cap = false;
      auto norm = [&](const W &w) { // only suffixes can be new
        for (int l : lens) {
          if (l > (int)w.size()) break;
          if (idx.count(w.substr(w.size() - l))) return false;
        }
        return true;
      };
      for (int n = 1; n <= L && !cap; n++) {
        vector<W> nx;
        for (auto &w : cur)
          for (int c = 0; c < NL; c++) {
            W x = w + char('a' + c);
            if (norm(x)) nx.push_back(x);
          }
        cur = nx;
        tot += cur.size();
        if (cur.size() > 200000) cap = true;
      }
      if (cap)
        dim = ">big";
      else if (cur.empty())
        dim = to_string(tot);
      else { // graph on cur
        unordered_map<W, int> id2;
        for (size_t i = 0; i < cur.size(); i++) id2[cur[i]] = i;
        int n = cur.size();
        vector<vector<int>> ad(n);
        for (int i = 0; i < n; i++)
          for (int c = 0; c < NL; c++) {
            W x = cur[i] + char('a' + c);
            if (norm(x)) { ad[i].push_back(id2[x.substr(1)]); }
          }
        if (L == 0) {
          int nl = 0;
          for (int c = 0; c < NL; c++)
            if (norm(W(1, char('a' + c)))) nl++;
          dim = nl ? "inf" : "1";
        } else { // cycle detect + count paths
          vector<int> indeg(n, 0);
          for (auto &v : ad)
            for (int y : v) indeg[y]++;
          vector<double> cnt(n, 1);
          queue<int> Q;
          int seen = 0;
          for (int i = 0; i < n; i++)
            if (!indeg[i]) Q.push(i);
          double extra = 0;
          while (!Q.empty()) {
            int x = Q.front();
            Q.pop();
            seen++;
            for (int y : ad[x]) {
              cnt[y] += cnt[x];
              extra += cnt[x];
              if (--indeg[y] == 0) Q.push(y);
            }
          }
          if (seen < n)
            dim = "inf";
          else
            dim = to_string((ll)(tot + extra));
        }
      }
    }
    cout << id << " " << st << " " << alive << " " << md << " " << dim << " |";
    if (!one)
      for (auto &t : tg) {
        bool to = TO;
        TO = false;
        T0 = chrono::steady_clock::now();
        Pl f = reduce(t);
        cout << " " << (TO ? "?" : f.empty() ? "Z" : "N");
        TO = to;
      }
    cout << " |";
    if (st == "FIN" && getenv("SHOW"))
      for (auto &g : B)
        if (g.alive) {
          cout << " " << g.lm << "->";
          if (g.tail.empty()) cout << "0";
          bool f1 = true;
          for (auto it = g.tail.rbegin(); it != g.tail.rend(); ++it) {
            if (!f1) cout << "+";
            f1 = false;
            if (it->second != 1 || it->first.empty()) cout << it->second;
            cout << it->first;
          }
          cout << ";";
        }
    cout << endl;
  }
}
