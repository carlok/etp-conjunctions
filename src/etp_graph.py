#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build ETP's single-law implication graph (general magmas) from data/full_entries.json.

Output: data/etp_graph.npz with
  imp[a,b]  = True  iff ETP proves Equation(a+1) => Equation(b+1)   (transitive closure)
  ref[a,b]  = True  iff ETP refutes Equation(a+1) => Equation(b+1)  (a magma satisfies a, refutes b)
Only entries with proven == true are used; conjectures are ignored.
Duality (data/duals.json, opposite magma) is applied to every entry.
Finite-only implications (variant.implication.finite == true) are ignored: this is the general graph.
Usage: python3 -I src/etp_graph.py <etp_repo> <out.npz>
"""
import json, sys, re
import numpy as np

N = 4694


def eqid(s):
    m = re.fullmatch(r"Equation(\d+)", s)
    if not m:
        return None
    return int(m.group(1)) - 1


def load_duals(repo):
    """dual[a] = index of the law obtained by reversing the operation (x◇y -> y◇x)."""
    dual = np.arange(N)
    for a, b in json.load(open(f"{repo}/data/duals.json")):
        dual[a - 1], dual[b - 1] = b - 1, a - 1
    return dual


def build(repo):
    fe = json.load(open(f"{repo}/data/full_entries.json"))
    dual = load_duals(repo)
    imp = np.zeros((N, N), dtype=bool)
    np.fill_diagonal(imp, True)
    sat_lists = []
    skipped = 0
    for e in fe:
        if not e["proven"]:
            continue
        v = e["variant"]
        if "implication" in v:
            if v["implication"]["finite"]:
                continue
            a, b = eqid(v["implication"]["lhs"]), eqid(v["implication"]["rhs"])
            if a is None or b is None or a >= N or b >= N:
                skipped += 1
                continue
            imp[a, b] = True
            imp[dual[a], dual[b]] = True  # opposite magma
        elif "facts" in v:
            s = [eqid(x) for x in v["facts"]["satisfied"]]
            r = [eqid(x) for x in v["facts"]["refuted"]]
            s = [x for x in s if x is not None and x < N]
            r = [x for x in r if x is not None and x < N]
            sat_lists.append((s, r))
            sat_lists.append(([int(dual[x]) for x in s], [int(dual[x]) for x in r]))  # opposite magma
        elif "unconditional" in v:
            b = eqid(v["unconditional"])
            if b is not None and b < N:
                imp[:, b] = True
                imp[:, dual[b]] = True
    # transitive closure (Warshall with numpy rows)
    for k in range(N):
        rows = imp[:, k]
        imp[rows] |= imp[k]
    # refutations: magma M satisfies all of s, refutes all of r.
    # M then satisfies every consequence of s and refutes every law implying something in r.
    ref = np.zeros((N, N), dtype=bool)
    for s, r in sat_lists:
        sat = np.zeros(N, dtype=bool)
        for a in s:
            sat |= imp[a]
        bad = np.zeros(N, dtype=bool)
        for b in r:
            bad |= imp[:, b]
        ref[np.ix_(sat, bad)] = True
    return imp, ref, skipped, dual


if __name__ == "__main__":
    repo, out = sys.argv[1], sys.argv[2]
    imp, ref, skipped, dual = build(repo)
    both = imp & ref
    unknown = ~(imp | ref)
    print("implications (closure, incl. reflexive):", int(imp.sum()))
    print("refuted pairs:", int(ref.sum()))
    print("contradictions (both):", int(both.sum()))
    print("unresolved pairs:", int(unknown.sum()))
    print("skipped entries:", skipped)
    np.savez_compressed(out, imp=imp, ref=ref, dual=dual)
