#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Map the two-axiom theories in arXiv:2612.19017 (appendix theory table) to ETP law ids,
then look each pair up in ETP's implication graph and in the (unpublished) conjunction census.
Usage: python3 -I map_paper_to_etp.py <appendix_theories.tex> <etp-conjunctions dir>
"""
import json, re, sys, subprocess
import numpy as np

tex, base = sys.argv[1], sys.argv[2].rstrip("/")

def tokens(s):
    return re.findall(r"[A-Za-z]|[()*=]", s)

def parse(s):
    toks = tokens(s); pos = 0
    def term():
        nonlocal pos
        left = atom()
        while pos < len(toks) and toks[pos] == "*":
            pos += 1
            left = ("*", left, atom())
        return left
    def atom():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t == "(":
            r = term(); assert toks[pos] == ")"; pos += 1; return r
        return t
    l = term(); assert toks[pos] == "="; pos += 1; r = term(); assert pos == len(toks)
    return l, r

def canon(l, r):
    m = {}
    def ren(t):
        if isinstance(t, str):
            if t not in m: m[t] = "v%d" % len(m)
            return m[t]
        return ("*", ren(t[1]), ren(t[2]))
    a = ren(l); b = ren(r)
    return (a, b)

def keys(eq):
    l, r = eq
    return {canon(l, r), canon(r, l)}

etp = {}
for i, line in enumerate(open(f"{base}/vendor/equational_theories/data/equations.txt"), 1):
    s = line.strip().replace("◇", "*")
    for k in keys(parse(s)):
        etp.setdefault(k, i)

def dual(t):
    if isinstance(t, str): return t
    return ("*", dual(t[2]), dual(t[1]))

rows = []
section = None
for line in open(tex):
    if "multicolumn" in line:
        mm = re.search(r"textbf\{([^}]*)\}", line)
        if mm: section = mm.group(1)
    mm = re.match(r"\\texttt\{(\d+)\} & \$(.*?)\$ & \$(.*?)\$", line.strip())
    if mm:
        tid, a1, a2 = mm.groups()
        a1 = a1.replace("\\star", "*"); a2 = a2.replace("\\star", "*")
        ids = []
        for a in (a1, a2):
            ks = keys(parse(a))
            hit = [etp[k] for k in ks if k in etp]
            ids.append(min(hit) if hit else None)
        rows.append((section, tid, a1, a2, ids))

cls = json.load(open(f"{base}/data/classes.json"))
rep_of = cls["rep_of"]; reps = cls["reps"]; kof = {r: k for k, r in enumerate(reps)}
cimp = np.load(f"{base}/data/class_imp.npy")
def imp(a, b):  # law a implies law b in ETP graph
    return bool(cimp[kof[rep_of[a - 1]], kof[rep_of[b - 1]]])

need = set()
for *_, ids in rows:
    if None not in ids:
        ra, rb = sorted((rep_of[ids[0] - 1], rep_of[ids[1] - 1]))
        need.add((ra, rb))
pe = {}
p = subprocess.Popen(["zstd", "-dc", f"{base}/release/census/pairs_emergent.tsv.zst"], stdout=subprocess.PIPE, text=True)
for line in p.stdout:
    f = line.split("\t") if "\t" in line else line.split(" ")
    a, b = int(f[0]), int(f[1])
    if (a, b) in need:
        pe[(a, b)] = dict(S=int(f[2]), collapse=int(f[3]), Em=int(f[4]), strongest=f[5].strip())
st = {}
p = subprocess.Popen(["zstd", "-dc", f"{base}/release/results/strongest_status.tsv.zst"], stdout=subprocess.PIPE, text=True)
for line in p.stdout:
    f = line.split()
    a, b = int(f[0]), int(f[1])
    if (a, b) in need:
        st.setdefault((a, b), {}).setdefault(f[5], 0)
        st[(a, b)][f[5]] += 1

print("section\ttheory\tA1\tA2\tE(A1)\tE(A2)\tA1=>A2\tA2=>A1\tA1=>assoc\tA2=>assoc\tcensus |S|\tcollapse\t|Em|\tstrongest\tstrongest status\tassoc(E4512) guessed")
for sec, tid, a1, a2, ids in rows:
    if None in ids:
        print(sec, tid, a1, a2, ids, "UNMAPPED", sep="\t"); continue
    x, y = ids
    ra, rb = sorted((rep_of[x - 1], rep_of[y - 1]))
    c = pe.get((ra, rb))
    strongest = c["strongest"] if c else "-"
    assoc_rep = rep_of[4512 - 1]
    # E4512 guessed iff some strongest member implies it, or a/b imply it
    g_assoc = "-"
    if c:
        sl = [int(s) for s in strongest.split(",") if s]
        g_assoc = any(imp(s, 4512) for s in sl)
    print(sec, tid, a1, a2, x, y, imp(x, y), imp(y, x), imp(x, 4512), imp(y, 4512),
          c["S"] if c else "-", c["collapse"] if c else "-", c["Em"] if c else "-",
          strongest, json.dumps(st.get((ra, rb), {})), g_assoc, sep="\t")
