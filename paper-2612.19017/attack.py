#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Attack facts A ∧ B ⊨ C (ETP law ids) with E, then Mace4. Writes results.jsonl.
Usage: python3 -I attack.py <facts.tsv> <equations.txt> <workdir> <jobs>
"""
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

facts_path, eqs_path, work, jobs = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
EQ = [l.strip().replace("◇", "*") for l in open(eqs_path)]

def parse(s):
    toks = re.findall(r"[a-z]|[()*=]", s); pos = 0
    def term():
        nonlocal pos
        l = atom()
        while pos < len(toks) and toks[pos] == "*":
            pos += 1; l = ("*", l, atom())
        return l
    def atom():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t == "(":
            r = term(); pos += 1; return r
        return t
    l = term(); pos += 1; r = term()
    return l, r

def tptp(t):
    return t.upper() if isinstance(t, str) else f"m({tptp(t[1])},{tptp(t[2])})"

def law_tptp(i):
    l, r = parse(EQ[i - 1])
    vs = sorted(set(re.findall(r"[a-z]", EQ[i - 1])))
    q = f"![{','.join(v.upper() for v in vs)}]: " if vs else ""
    return f"{q}{tptp(l)} = {tptp(r)}"

def run(fact):
    tid, a, b, c, cstat = fact
    name = f"{tid}_{a}_{b}_{c}"
    p = os.path.join(work, name + ".p")
    with open(p, "w") as f:
        f.write(f"fof(a1, axiom, {law_tptp(a)}).\nfof(a2, axiom, {law_tptp(b)}).\nfof(g, conjecture, {law_tptp(c)}).\n")
    res = dict(theory=tid, A=a, B=b, C=c, census=cstat)
    try:
        o = subprocess.run(["eprover", "--auto", "-s", "--cpu-limit=10", p], capture_output=True, text=True, timeout=30).stdout
    except subprocess.TimeoutExpired:
        o = ""
    m = re.search(r"SZS status (\w+)", o)
    res["E"] = m.group(1) if m else "none"
    if res["E"] == "Theorem":
        res["status"] = "proved"; return res
    mi = os.path.join(work, name + ".in")
    with open(mi, "w") as f:
        f.write("assign(max_seconds, 20).\nassign(start_size, 2).\nassign(end_size, 10).\n"
                f"formulas(assumptions).\n{EQ[a-1]}.\n{EQ[b-1]}.\nend_of_list.\n"
                f"formulas(goals).\n{EQ[c-1]}.\nend_of_list.\n")
    try:
        mo = subprocess.run(["mace4", "-f", mi], capture_output=True, text=True, timeout=40).stdout
    except subprocess.TimeoutExpired:
        mo = ""
    mm = re.search(r"interpretation\( (\d+),.*?function\(\*\(_,_\), \[([^\]]*)\]", mo, re.S)
    if mm:
        res["status"] = "refuted"; res["n"] = int(mm.group(1))
        res["table"] = [int(x) for x in mm.group(2).split(",")]
    else:
        res["status"] = "open"
        res["mace4"] = "exhausted" if "exit (exhausted)" in mo else "timeout_or_other"
    return res

facts = []
for line in open(facts_path):
    t, a, b, c, s = line.split()
    facts.append((t, int(a), int(b), int(c), s))
with ThreadPoolExecutor(jobs) as ex, open(os.path.join(work, "results.jsonl"), "w") as out:
    for r in ex.map(run, facts):
        out.write(json.dumps(r) + "\n"); out.flush()
print("done", len(facts))
