// SPDX-License-Identifier: Apache-2.0
// Unit tests for lawcore.h: encodings, assignment counters, canonical forms.
// Build: clang++ -std=c++17 -O2 -Ibuild -Isrc tests/test_core.cpp -o build/test_core
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <random>
#include <set>
#include <vector>

#include "lawcore.h"

template <int N> static void check_counter() {
  for (int nv = 1; nv <= 6; nv++) {
    uint32_t end = 1u << (2 * nv), cnt = 0;
    std::set<uint32_t> seen;
    for (uint32_t a = 0; a < end; a = next_asg<N>(a)) {
      for (int d = 0; d < nv; d++) assert(((a >> (2 * d)) & 3u) < (uint32_t)N);
      seen.insert(a);
      cnt++;
    }
    uint32_t expect = 1;
    for (int d = 0; d < nv; d++) expect *= N;
    assert(cnt == expect && seen.size() == expect);
  }
}

static void make_perms(int n, std::vector<uint32_t> &perms) {
  std::vector<int> p(n);
  for (int i = 0; i < n; i++) p[i] = i;
  do {
    uint32_t P = 0;
    for (int j = 0; j < n; j++) P |= (uint32_t)p[j] << (2 * j);
    for (int j = 0; j < n; j++) P |= (uint32_t)j << (8 + 2 * p[j]);
    perms.push_back(P);
  } while (std::next_permutation(p.begin(), p.end()));
}

int main() {
  check_counter<2>();
  check_counter<3>();
  check_counter<4>();
  std::mt19937_64 rng(12345);
  for (int k = 0; k < 1000000; k++) {
    uint32_t t = (uint32_t)rng();
    assert(lex4_to_storage(t) == lex_to_storage<4>(t));
    assert(storage_to_lex<4>(lex4_to_storage(t)) == t);
  }
  for (uint64_t t = 0; t < 19683; t++) assert(storage_to_lex<3>(lex_to_storage<3>(t)) == t);
  // canonical form: brute-force orbit minimum on random 4x4 tables
  std::vector<uint32_t> perms;
  make_perms(4, perms);
  for (int k = 0; k < 200000; k++) {
    uint32_t s = lex4_to_storage((uint32_t)rng());
    uint64_t me = storage_to_lex<4>(s), best = me;
    uint32_t stab = 0;
    for (uint32_t P : perms) {
      uint32_t c = 0;
      for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++) {
          uint32_t pa = (P >> (2 * a)) & 3, pb = (P >> (2 * b)) & 3;
          uint32_t v = (s >> (2 * (4 * pa + pb))) & 3;
          c |= ((P >> (8 + 2 * v)) & 3) << (2 * (4 * a + b));
        }
      uint64_t cl = storage_to_lex<4>(c);
      best = std::min(best, cl);
      if (c == s) stab++;
    }
    uint32_t got = canon_stab<4>(s, perms.data(), 24);
    assert((got != 0) == (best == me));
    if (got) assert(got == stab);
  }
  printf("test_core OK\n");
  return 0;
}
