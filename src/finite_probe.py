#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Provers with finiteness hypotheses: does  A1 ∧ ... ∧ Ak ⊨ C  hold in every FINITE magma?

In a finite set, a map is injective iff it is surjective. We add that equivalence, as first-order axioms, for
some maps definable in a magma. They hold in every finite magma, so a proof with them proves the implication
for all finite magmas (not for infinite ones).

  maps, set LRS:  L_a(y) = a◇y and R_a(y) = y◇a for every a, S(x) = x◇x
  maps, set full: LRS plus x ↦ x◇(x◇x) and x ↦ (x◇x)◇x

  finite_probe.py tptp SET C A1 [A2 ...]           print the problem
  finite_probe.py run PROVER SET T JOBS FACTS OUT   FACTS lines "A B C" (k = 2) or "A - C" (k = 1)
      PROVER: vampire (--mode casc) | vsat (vampire portfolio, schedule casc_sat) | esched (eprover --auto-schedule);  SET: none | LRS | full
      Records are labelled PROVER-fin-SET; facts already in OUT with that label and T are skipped.
"""
import json
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import prove as P  # noqa: E402

INJ = "(![Y1,Y2]: ({f1} = {f2} => Y1 = Y2))"
SUR = "(![W]: ?[Y]: {f} = W)"


def map_axioms(name, f, params=""):
    """f: TPTP term in the variable Y (and parameters). Two axioms: injective => surjective and back."""
    inj = INJ.format(f1=f.replace("Y", "Y1"), f2=f.replace("Y", "Y2"))
    sur = SUR.format(f=f)
    q = f"![{params}]: " if params else ""
    return [f"fof(fin_{name}_is,axiom,{q}({inj} => {sur})).",
            f"fof(fin_{name}_si,axiom,{q}({sur} => {inj}))."]


def finiteness(setname):
    if setname == "none":
        return []
    ax = map_axioms("L", "m(A,Y)", "A") + map_axioms("R", "m(Y,A)", "A") + map_axioms("S", "m(Y,Y)")
    if setname == "full":
        ax += map_axioms("T1", "m(Y,m(Y,Y))") + map_axioms("T2", "m(m(Y,Y),Y)")
    return ax


def problem(setname, c, hyps):
    lines = [P.tptp_law(a, "axiom", f"eq{a}") for a in hyps]
    lines += finiteness(setname)
    lines.append(P.tptp_law(c, "conjecture", f"goal{c}"))
    return "\n".join(lines) + "\n"


def run_one(prover, setname, T, hyps, c):
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        p = os.path.join(td, "p.p")
        open(p, "w").write(problem(setname, c, hyps))
        if prover == "vampire":
            cmd = ["vampire", "--mode", "casc", "-t", f"{T}s", "--proof", "tptp", p]
        elif prover == "vsat":
            cmd = ["vampire", "--mode", "portfolio", "--schedule", "casc_sat", "-t", f"{T}s", p]
        else:
            cmd = ["eprover", "--auto-schedule", f"--cpu-limit={T}", "--proof-object", "-s", p]
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=T + 30)
            out = r.stdout + r.stderr
        except subprocess.TimeoutExpired as e:
            out = e.stdout.decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
    st = P.szs(out) or "Unknown"
    status = ("Theorem" if st in ("Theorem", "Unsatisfiable", "ContradictoryAxioms")
              else "CounterSatisfiable" if st in ("CounterSatisfiable", "Satisfiable") else "Unknown")
    rec = dict(hyps=list(hyps), c=c, prover=f"{prover}-fin-{setname}", T=T, status=status, szs=st,
               secs=round(time.time() - t0, 3), host=P.HOST)
    if status == "Theorem":
        rec["proof"] = out[-200000:]
    return rec


def main():
    if sys.argv[1] == "tptp":
        setname, c, *hyps = sys.argv[2:]
        print(problem(setname, int(c), [int(h) for h in hyps]), end="")
        return
    _, _, prover, setname, T, jobs, facts, outp = sys.argv
    T, jobs, label = int(T), int(jobs), f"{prover}-fin-{setname}"
    todo = []
    for line in open(facts):
        x = line.split()
        if len(x) >= 3:
            hyps = tuple(int(h) for h in x[:2] if h != "-")
            todo.append((hyps, int(x[2])))
    done = set()
    if os.path.exists(outp):
        for line in open(outp):
            r = json.loads(line)
            if r["prover"] == label and r["T"] == T:
                done.add((tuple(r["hyps"]), r["c"]))
    todo = [f for f in todo if f not in done]
    P.laws()
    t0 = time.time()
    with open(outp, "a") as fo, ThreadPoolExecutor(jobs) as ex:
        for n, rec in enumerate(ex.map(lambda f: run_one(prover, setname, T, *f), todo), 1):
            fo.write(json.dumps(rec) + "\n")
            fo.flush()
    print(f"done {len(todo)} {label} T={T} in {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
