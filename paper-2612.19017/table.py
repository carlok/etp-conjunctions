#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build the per-theory summary (markdown) and per-fact TSV from results.jsonl and the paper map.
Usage: python3 -I table.py <results.jsonl> <paper_etp_map.tsv> <equations.txt> <out_dir>
"""
import collections, json, sys

res_path, mp, eqs, out = sys.argv[1:5]
LAWS = [l.strip() for l in open(eqs)]
R = [json.loads(l) for l in open(res_path)]
th = []
for i, line in enumerate(open(mp)):
    f = line.rstrip("\n").split("\t")
    if i:
        th.append(dict(cohort=f[0], id=f[1], a1=f[2], a2=f[3], A=f[4], B=f[5]))
by = collections.defaultdict(list)
for r in R:
    by[r["theory"]].append(r)

with open(f"{out}/theories37_facts.tsv", "w") as o:
    o.write("theory\tE_A1\tE_A2\tE_C\tC\tstatus\tmethod\tmodel_size\tcensus_status_before\tcountermodel_table_row_major\n")
    for r in sorted(R, key=lambda r: (r["theory"], r["C"])):
        meth = "E 10s" if r["status"] == "proved" else ("Mace4" if r["status"] == "refuted" else f"E 10s {r['E']}; Mace4 2-10 {r.get('mace4')}")
        o.write(f"{r['theory']}\tE{r['A']}\tE{r['B']}\tE{r['C']}\t{LAWS[r['C']-1]}\t{r['status']}\t{meth}\t"
                f"{r.get('n', '')}\t{r['census']}\t{','.join(map(str, r.get('table', [])))}\n")

lines = ["| cohort (A.7) | theory | A1 | A2 | ETP | guesses | proved | refuted | open | smallest refuting model |",
         "|---|---|---|---|---|---:|---:|---:|---:|---:|"]
tot = collections.Counter()
for t in th:
    rs = by.get(t["id"], [])
    c = collections.Counter(r["status"] for r in rs)
    tot.update(c); tot["guesses"] += len(rs)
    sizes = [r["n"] for r in rs if r["status"] == "refuted"]
    lines.append(f"| {t['cohort']} | {t['id']} | ${t['a1']}$ | ${t['a2']}$ | E{t['A']} ∧ E{t['B']} | {len(rs)} | "
                 f"{c['proved']} | {c['refuted']} | {c['open']} | {min(sizes) if sizes else '-'} |")
lines.append(f"| **total** | | | | | **{tot['guesses']}** | **{tot['proved']}** | **{tot['refuted']}** | **{tot['open']}** | |")
open(f"{out}/theories37_summary.table.md", "w").write("\n".join(lines) + "\n")
print(dict(tot))
