#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""List every strongest guess (A, B, C) of the census for the paper's theories, using the paper's own
ETP laws as A and B (not the class representatives). Writes facts.tsv:
theory  A  B  C  census_status
Usage: python3 -I facts.py <paper_etp_map.tsv> <etp-conjunctions dir> <out.tsv>
"""
import json, subprocess, sys

mp, base, out = sys.argv[1], sys.argv[2].rstrip("/"), sys.argv[3]
cls = json.load(open(f"{base}/data/classes.json"))
rep_of = cls["rep_of"]
theories = []
for i, line in enumerate(open(mp)):
    f = line.rstrip("\n").split("\t")
    if i == 0 or not f[4].isdigit():
        continue
    theories.append((f[1], int(f[4]), int(f[5])))
want = {}
for tid, a, b in theories:
    want.setdefault(tuple(sorted((rep_of[a - 1], rep_of[b - 1]))), []).append((tid, a, b))
rows = []
p = subprocess.Popen(["zstd", "-dc", f"{base}/release/results/strongest_status.tsv.zst"], stdout=subprocess.PIPE, text=True)
for line in p.stdout:
    f = line.split()
    k = (int(f[0]), int(f[1]))
    if k in want:
        for tid, a, b in want[k]:
            rows.append((tid, a, b, int(f[2]), f[5]))
seen = {t for t, *_ in rows}
with open(out, "w") as o:
    for r in sorted(rows):
        o.write("\t".join(map(str, r)) + "\n")
print("theories:", len(theories), "with guesses:", len(seen), "facts:", len(rows))
print("no guess:", [t for t, *_ in theories if t not in seen])
