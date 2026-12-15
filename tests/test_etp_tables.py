#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the law compiler + evaluators against ETP's own satisfaction data.

Every `Table [[...]]` in All4x4Tables/data/*.txt is followed by `Proves [...]`, the
exhaustive list of laws the table satisfies. Our law vector must match it exactly.
Tables of order <= 4 are evaluated by both the fast core and the generic evaluator
(cpu_ref eval --both); larger ones by the generic evaluator.
Usage: python3 -I tests/test_etp_tables.py <etp_repo> <cpu_ref binary>
"""
import glob
import json
import re
import subprocess
import sys

NLAWS = 4694


def read_tables(path):
    s = open(path).read()
    out = []
    for m in re.finditer(r"Table (\[\[.*?\]\])\s*\nProves \[([^\]]*)\]", s):
        T = json.loads(m.group(1))
        proves = sorted(int(x) for x in m.group(2).split(",") if x.strip())
        out.append((T, proves))
    return out


def vec_to_laws(hexline):
    words = [int(hexline[8 * i: 8 * i + 8], 16) for i in range(len(hexline) // 8)]
    return [w * 32 + j + 1 for w, x in enumerate(words) for j in range(32) if x >> j & 1 and w * 32 + j < NLAWS]


def run(binary, tables, mode):
    inp = "\n".join(f"{len(T)} " + " ".join(str(e) for row in T for e in row) for T in tables) + "\n"
    r = subprocess.run([binary, "eval"] + ([mode] if mode else []), input=inp, capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"cpu_ref failed: {r.stderr}")
    return [vec_to_laws(l) for l in r.stdout.split()]


def main():
    repo, binary = sys.argv[1], sys.argv[2]
    files = sorted(glob.glob(f"{repo}/equational_theories/Generated/All4x4Tables/data/*.txt"))
    total = bad = 0
    for f in files:
        tabs = read_tables(f)
        if not tabs:
            continue
        small = [(T, p) for T, p in tabs if len(T) <= 4]
        large = [(T, p) for T, p in tabs if len(T) > 4]
        fails = 0
        for group, mode in ((small, "--both"), (large, None)):
            if not group:
                continue
            got = run(binary, [T for T, _ in group], mode)
            for (T, p), g in zip(group, got):
                if g != p:
                    fails += 1
                    if fails <= 3:
                        print("  MISMATCH", f.split("/")[-1], T, "missing", sorted(set(p) - set(g))[:10],
                              "extra", sorted(set(g) - set(p))[:10])
        sizes = sorted({len(T) for T, _ in tabs})
        print(f"{f.split('/')[-1]}: {len(tabs)} tables, sizes {sizes}, mismatches {fails}")
        total += len(tabs)
        bad += fails
    print(f"TOTAL tables {total}, mismatches {bad}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
