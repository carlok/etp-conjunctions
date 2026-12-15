#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Order <= 2 validation against Le Floch's 59 classes (Lean Zulip, Sep 21 2025).

Guessed closure of a conjunction X of laws E1..E46:
    Cl(X) = { L in E1..E46 : L holds in every magma of our set that satisfies all of X }
(the 1-element magma satisfies everything, so Cl(X) is the full set when no other magma fits).
The closed sets are exactly the intersections of the row projections onto E1..E46.
We count them and compare with the 59 representatives and the 129 generating implications
listed in the Zulip post (law numbers parsed from LEFLOCH_FILE).
Usage: python3 -I src/validate_order2.py LEFLOCH_FILE OUT.json VEC.bin... [--hex FILE]
"""
import json
import re
import sys

import numpy as np

NW = 147
LAWS = list(range(1, 47))


def load_lvec(path):
    b = open(path, "rb").read()
    assert b[:4] == b"LVEC"
    D = int.from_bytes(b[20:28], "little")
    rec = np.dtype([("v", "<u4", NW), ("c", "<u8"), ("r", "<u8")])
    return np.frombuffer(b, dtype=rec, count=D, offset=28)["v"]


def proj(vecs):
    out = set()
    for v in vecs:
        m = 0
        for i, L in enumerate(LAWS):
            if (int(v[(L - 1) >> 5]) >> ((L - 1) & 31)) & 1:
                m |= 1 << i
        out.add(m)
    return out


def main():
    lf, outp = sys.argv[1], sys.argv[2]
    rows = set()
    args = sys.argv[3:]
    i = 0
    while i < len(args):
        if args[i] == "--hex":
            for line in open(args[i + 1]):
                h = line.strip()
                rows |= proj([np.array([int(h[8 * w: 8 * w + 8], 16) for w in range(NW)], dtype=np.uint32)])
            i += 2
        else:
            v = load_lvec(args[i])
            # project with numpy: bit (L-1) of word (L-1)>>5
            bits = np.zeros((len(v), len(LAWS)), dtype=bool)
            for j, L in enumerate(LAWS):
                bits[:, j] = (v[:, (L - 1) >> 5] >> np.uint32((L - 1) & 31)) & 1
            weights = (1 << np.arange(len(LAWS), dtype=np.uint64)).astype(np.uint64)
            rows |= set(int(x) for x in np.unique((bits.astype(np.uint64) * weights).sum(axis=1)))
            i += 1
    full = (1 << len(LAWS)) - 1
    closed = {full}
    frontier = set(rows)
    closed |= rows
    while frontier:
        new = set()
        for a in frontier:
            for b in list(closed):
                c = a & b
                if c not in closed:
                    new.add(c)
        closed |= new
        frontier = new

    def cl(X):
        m = full
        for r in rows:
            if all((r >> (L - 1)) & 1 for L in X):
                m &= r
        return m

    def laws_of(m):
        return [L for i, L in enumerate(LAWS) if (m >> i) & 1]

    # parse Le Floch's representatives and generating implications
    txt = open(lf).read()
    sec = txt[txt.index("Representatives of equivalence classes of conjunctions"):txt.index("Then the minimal implications")]
    rep_lines = [l.strip() for l in sec.splitlines()[1:] if re.match(r"^\d", l.strip())]
    reps = [[int(x) for x in re.split(r"\s*∧\s*", re.sub(r"\(.*\)", "", l).strip())] for l in rep_lines]
    sec2 = txt[txt.index("\nMinimal implications that generate the whole graph"):txt.index("In principle, this is enough data")]
    imps = []
    for l in sec2.splitlines()[1:]:
        if "⇒" in l and re.match(r"^\s*\d", l):
            a, b = l.split("⇒")
            imps.append(([int(x) for x in a.split("∧")], [int(x) for x in b.split("∧")]))
    cls = [cl(X) for X in reps]
    res = dict(
        rows_projected=len(rows),
        closed_sets=len(closed),
        lefloch_reps=len(reps),
        lefloch_reps_distinct_closures=len(set(cls)),
        lefloch_closures_all_closed=all(c in closed for c in cls),
        closed_sets_not_in_lefloch=[laws_of(c) for c in closed if c not in set(cls)],
        lefloch_generating_implications=len(imps),
        implications_failing_in_our_data=[],
    )
    for X, Y in imps:
        if not all((cl(X) >> (L - 1)) & 1 for L in Y):
            res["implications_failing_in_our_data"].append([X, Y])
    # full implication graph comparison between the 59: ours vs transitive closure of his generators
    n = len(reps)
    ours = [[(cls[j] & ~cls[i]) == 0 for j in range(n)] for i in range(n)]  # rep i implies rep j
    idx = {tuple(sorted(r)): k for k, r in enumerate(reps)}

    def find(Y):
        k = idx.get(tuple(sorted(Y)))
        if k is not None:
            return [k]
        res["unmatched_labels"] = res.get("unmatched_labels", []) + [Y]
        return []

    his = [[i == j for j in range(n)] for i in range(n)]
    for X, Y in imps:
        a, b = find(X), find(Y)
        if a and b:
            his[a[0]][b[0]] = True
    for k in range(n):
        for i in range(n):
            if his[i][k]:
                for j in range(n):
                    if his[k][j]:
                        his[i][j] = True
    res["graph_disagreements"] = [[reps[i], reps[j], ours[i][j], his[i][j]] for i in range(n) for j in range(n) if ours[i][j] != his[i][j]]
    res["graph_edges_ours"] = sum(ours[i][j] for i in range(n) for j in range(n) if i != j)
    json.dump(res, open(outp, "w"), indent=1)
    for k, v in res.items():
        print(k, v if not isinstance(v, list) else (len(v), v[:5]))


if __name__ == "__main__":
    main()
