#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Collect ETP's finite magmas of order >= 5 (the "extra" refuting set) and compute their law vectors.

Sources (ETP repo):
  equational_theories/Generated/All4x4Tables/data/*.txt   (Table [[...]] lines)
  data/interesting_finite_magmas/*.txt                     (Table [[...]] lines)
  data/smallest_magma_examples.txt, data/small_magma_examples.txt  ("<eq> [[...]]" lines)
Order <= 4 tables are skipped (the exhaustive sweep covers them). Duplicates are removed.
Output: OUT.tsv with columns  source  order  table_json  law_vector_hex
Usage: python3 -I src/extra_magmas.py <etp_repo> <cpu_ref> <OUT.tsv>
"""
import glob
import json
import re
import subprocess
import sys

repo, binary, out = sys.argv[1:4]
files = sorted(glob.glob(f"{repo}/equational_theories/Generated/All4x4Tables/data/*.txt"))
files += sorted(glob.glob(f"{repo}/data/interesting_finite_magmas/*.txt"))
files += [f"{repo}/data/smallest_magma_examples.txt", f"{repo}/data/small_magma_examples.txt"]
seen = {}
for f in files:
    s = open(f).read()
    for m in re.finditer(r"(\[\[[\d,\s\[\]]*?\]\])", s):
        T = json.loads(m.group(1))
        n = len(T)
        if n <= 4 or any(len(row) != n for row in T) or any(not (0 <= e < n) for row in T for e in row):
            continue
        key = json.dumps(T, separators=(",", ":"))
        seen.setdefault(key, f.split("/")[-1])
tabs = list(seen.items())
inp = "\n".join(f"{len(json.loads(k))} " + " ".join(str(e) for row in json.loads(k) for e in row) for k, _ in tabs) + "\n"
r = subprocess.run([binary, "eval"], input=inp, capture_output=True, text=True, check=True)
vecs = r.stdout.split()
assert len(vecs) == len(tabs)
with open(out, "w") as fo:
    for (k, src), v in zip(tabs, vecs):
        fo.write(f"{src}\t{len(json.loads(k))}\t{k}\t{v}\n")
from collections import Counter
print("extra magmas (order >= 5, distinct tables):", len(tabs))
print("by source:", dict(Counter(src for _, src in tabs)))
print("by order:", sorted(Counter(len(json.loads(k)) for k, _ in tabs).items()))
