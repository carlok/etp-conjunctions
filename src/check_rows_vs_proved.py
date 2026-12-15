# SPDX-License-Identifier: Apache-2.0
"""Row-level consistency check: no refuting row may contradict a proved fact.

  check_rows_vs_proved.py PROOFS_FROM.sh HEX [HEX ...]

Proved facts are the `Theorem` records of every result file listed in the R=(...) array of
src/final_summaries.sh. Rows are law vectors in census hex format (147 words of 8 hex digits; law
E_k is bit (k-1) mod 32 of word (k-1) // 32). A row contradicts a proved fact (A, B, C) if A and B
hold in it and C fails. Prints counts and exits 1 on any contradiction.
"""
import json
import re
import sys

import numpy as np

NW, NL = 147, 4694
script, hexes = sys.argv[1], sys.argv[2:]
src = open(script).read()
files = re.findall(r"work/[\w/.]+\.jsonl", src.split("R=(")[1].split(")")[0])
proved = set()
for f in files:
    for line in open(f):
        r = json.loads(line)
        if r.get("status") == "Theorem":
            proved.add((r["a"], r["b"], r["c"]))

rows, seen = [], set()
for h in hexes:
    for line in open(h):
        s = line.strip()
        if not s or s in seen:
            continue
        if len(s) != NW * 8:
            sys.exit(f"bad hex line in {h}")
        seen.add(s)
        rows.append(np.array([int(s[8 * w:8 * w + 8], 16) for w in range(NW)], dtype=np.uint32))
M = np.stack(rows)                                          # rows x words
bits = ((M[:, :, None] >> np.arange(32, dtype=np.uint32)) & 1).reshape(len(rows), NW * 32)[:, :NL].astype(bool)
cols = np.packbits(bits.T, axis=1)                          # laws x ceil(rows/8)

bad = []
for a, b, c in proved:
    hit = cols[a - 1] & cols[b - 1] & ~cols[c - 1]
    if hit.any():
        bad.append((a, b, c, int(np.unpackbits(hit)[: len(rows)].sum())))
print(f"result files {len(files)}; proved facts {len(proved)}; distinct rows {len(rows)}; contradicted {len(bad)}")
for x in bad[:20]:
    print("CONTRADICTION", *x)
sys.exit(1 if bad else 0)
