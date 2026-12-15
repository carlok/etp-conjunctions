#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Equivalence classes of the 4694 laws under ETP's true implication graph.

Reads data/etp_graph.npz (from etp_graph.py). Writes data/classes.json:
  rep_of[law-1]   = representative law id (smallest id in the class)
  reps            = sorted list of representative ids
  members[k]      = law ids in class k (k indexes reps)
and data/class_imp.npy: bool matrix cimp[k,l] = rep k implies rep l.
Usage: python3 -I src/classes.py data/etp_graph.npz data/
"""
import json
import sys

import numpy as np

g = np.load(sys.argv[1])
imp = g["imp"]
out = sys.argv[2].rstrip("/")
N = imp.shape[0]
eq = imp & imp.T
rep_of = np.array([int(np.argmax(eq[i])) for i in range(N)])  # smallest index equivalent to i
reps = sorted(set(rep_of.tolist()))
k_of = {r: k for k, r in enumerate(reps)}
members = [[] for _ in reps]
for i in range(N):
    members[k_of[rep_of[i]]].append(i + 1)
cimp = imp[np.ix_(reps, reps)]
# sanity: implication between classes is a partial order (antisymmetric, transitive)
assert not (cimp & cimp.T & ~np.eye(len(reps), dtype=bool)).any()
inc = ~(cimp | cimp.T)
iu = np.triu_indices(len(reps), 1)
n_pairs = len(iu[0])
n_inc = int(inc[iu].sum())
sizes = sorted((len(m) for m in members), reverse=True)
json.dump(dict(rep_of=[int(r) + 1 for r in rep_of], reps=[r + 1 for r in reps], members=members),
          open(f"{out}/classes.json", "w"))
np.save(f"{out}/class_imp.npy", cimp)
print("classes:", len(reps))
print("largest classes:", sizes[:5], "class of E2 size:", len(members[k_of[rep_of[1]]]))
print("unordered pairs of classes:", n_pairs, "incomparable:", n_inc, "comparable:", n_pairs - n_inc)
for lim, hi in ((1, 7), (2, 46), (3, 410), (4, 4694)):
    ks = [k for k, r in enumerate(reps) if r + 1 <= hi]
    sub = inc[np.ix_(ks, ks)]
    m = len(ks)
    print(f"order<={lim}: classes with rep id<={hi}: {m}, incomparable pairs: {int(sub[np.triu_indices(m, 1)].sum())}")
