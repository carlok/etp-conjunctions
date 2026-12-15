#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent checks on results.jsonl (own parser and evaluator, no shared code with attack.py).
1. every countermodel satisfies A and B and violates C;
2. no countermodel of a theory violates a target that E proved for that theory;
3. in ETP's graph neither A nor B alone implies C (emergence), and A, B are incomparable.
Usage: python3 -I verify.py <results.jsonl> <equations.txt> <classes.json> <class_imp.npy>
"""
import itertools, json, sys
import numpy as np

res_path, eqs, cj, ci = sys.argv[1:5]
LAWS = [l.strip() for l in open(eqs)]

def parse(s):
    s = s.replace(" ", "")
    def term(i):
        t, i = atom(i)
        while i < len(s) and s[i] == "◇":
            u, i = atom(i + 1); t = (t, u)
        return t, i
    def atom(i):
        if s[i] == "(":
            t, i = term(i + 1); assert s[i] == ")"; return t, i + 1
        return s[i], i + 1
    l, i = term(0); assert s[i] == "="; r, i = term(i + 1); assert i == len(s)
    return l, r

def holds(law, n, tab):
    l, r = parse(LAWS[law - 1])
    vs = sorted(set(c for c in LAWS[law - 1] if c.isalpha()))
    def ev(t, env):
        return env[t] if isinstance(t, str) else tab[ev(t[0], env) * n + ev(t[1], env)]
    for vals in itertools.product(range(n), repeat=len(vs)):
        env = dict(zip(vs, vals))
        if ev(l, env) != ev(r, env):
            return False
    return True

cls = json.load(open(cj)); rep_of = cls["rep_of"]; kof = {r: k for k, r in enumerate(cls["reps"])}
cimp = np.load(ci)
imp = lambda a, b: bool(cimp[kof[rep_of[a - 1]], kof[rep_of[b - 1]]])

R = [json.loads(l) for l in open(res_path)]
bad = 0
models = {}
for r in R:
    if not imp(r["A"], r["B"]) and not imp(r["B"], r["A"]) and not imp(r["A"], r["C"]) and not imp(r["B"], r["C"]):
        pass
    else:
        print("NOT EMERGENT/INCOMPARABLE", r["theory"], r["C"]); bad += 1
    if r["status"] == "refuted":
        n, t = r["n"], r["table"]
        ok = holds(r["A"], n, t) and holds(r["B"], n, t) and not holds(r["C"], n, t)
        if not ok:
            print("BAD MODEL", r["theory"], r["C"]); bad += 1
        models.setdefault(r["theory"], []).append((n, t))
cross = 0
for r in R:
    if r["status"] == "proved":
        for n, t in models.get(r["theory"], []):
            cross += 1
            if not holds(r["C"], n, t):
                print("CONTRADICTION", r["theory"], r["C"]); bad += 1
print("facts", len(R), "models checked", sum(len(v) for v in models.values()), "proved-vs-model checks", cross, "problems", bad)
