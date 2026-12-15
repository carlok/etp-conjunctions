#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Refute facts with the structured-family magmas of order 5-8.

  family_refute.py FACTS OUT.jsonl FAMILY.tsv [FAMILY.tsv ...]

FACTS: lines "A B C ...". FAMILY.tsv: family_sweep output "N family param table hex" (table row-major,
entry (a,b) = a ◇ b; hex = the 4,694-bit law vector). For every fact, the first family row (files in the
order given, rows in file order) in which A and B hold and C fails is written as a CounterModel record
{"a","b","c","prover": "family-<family><N>","T": 0,"status": "CounterModel","model": rows,"param": ...}.
The vectors come from family_sweep; check the written models with verify_models.py, which recomputes
them with the independent evaluator.
"""
import json
import sys

import numpy as np


def main():
    facts_p, outp, fams = sys.argv[1], sys.argv[2], sys.argv[3:]
    rows, hexes = [], []
    for p in fams:
        for line in open(p):
            n, fam, param, table, hx = line.rstrip("\n").split("\t")
            rows.append((int(n), fam, param, table))
            hexes.append(hx)
    w = np.array([[int(h[8 * i:8 * i + 8], 16) for i in range(147)] for h in hexes], dtype=np.uint32)
    bits = np.unpackbits(w.view(np.uint8), axis=1, bitorder="little").astype(bool)  # bits[:, k-1] = law E_k
    n_f = n_r = 0
    with open(outp, "w") as fo:
        for line in open(facts_p):
            x = line.split()
            if len(x) < 3:
                continue
            a, b, c = map(int, x[:3])
            n_f += 1
            hit = np.flatnonzero(bits[:, a - 1] & bits[:, b - 1] & ~bits[:, c - 1])
            if hit.size == 0:
                continue
            n, fam, param, table = rows[hit[0]]
            t = list(map(int, table.split()))
            model = [t[i * n:(i + 1) * n] for i in range(n)]
            fo.write(json.dumps(dict(a=a, b=b, c=c, prover=f"family-{fam}{n}", T=0, secs=0.0,
                                     status="CounterModel", model=model, param=param)) + "\n")
            n_r += 1
    print(f"facts {n_f} family rows {len(rows)} refuted {n_r}")


if __name__ == "__main__":
    main()
