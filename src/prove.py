#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Prover driver for conjunction implications A ∧ B ⊨ C (ETP law ids).

  prove.py tptp A B C                         print the TPTP problem
  prove.py run PROVER T JOBS FACTS OUT.jsonl  run PROVER on every "A B C" line of FACTS
      PROVER: e        eprover --auto (proof object kept for Theorem)
              esched   eprover --auto-schedule (E's strategy schedule; used for long limits)
              vampire  vampire --mode casc (proof kept for Theorem)
              mace4    countermodel search, sizes 5..8 (model kept); env MACE4_SIZES=LO-HI changes the sizes
                       (records are then labelled mace4-LO-HI)
      T: CPU seconds per problem; JOBS: parallel processes.
      Facts already present in OUT.jsonl (same prover and timeout) are skipped (restartable).
      Optional files in the working directory: stop_epoch.txt (no new problem starts after this Unix time;
      unstarted facts are simply not written) and shuffle_seed.txt (facts are tried in a seeded random order).
Status values: Theorem, CounterSatisfiable (E saturation: no proof exists),
               CounterModel (mace4 model of A, B and not C), Unknown, Error.
Tool versions are recorded by the caller (manifest).
"""
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import laws as L  # noqa: E402

EQ = os.path.join(HERE, "..", "vendor", "equational_theories", "equational_theories", "Generated",
                  "All4x4Tables", "src", "equations.txt")
_LAWS = None
HOST = os.environ.get("PROVE_HOST", "mac")  # recorded in every result


def laws():
    global _LAWS
    if _LAWS is None:
        _LAWS = {d["id"]: d for d in L.parse_file(EQ)}
    return _LAWS


def tptp_term(t):
    return t.upper() if isinstance(t, str) else f"m({tptp_term(t[0])},{tptp_term(t[1])})"


def p9_term(t):
    return t if isinstance(t, str) else f"({p9_term(t[0])} * {p9_term(t[1])})"


def tptp_law(i, role, name):
    d = laws()[i]
    vs = ",".join(v.upper() for v in d["binders"])
    return f"fof({name},{role},![{vs}]: {tptp_term(d['lhs'])} = {tptp_term(d['rhs'])})."


def tptp(a, b, c):
    return "\n".join([tptp_law(a, "axiom", f"eq{a}"), tptp_law(b, "axiom", f"eq{b}"),
                      tptp_law(c, "conjecture", f"goal{c}")]) + "\n"


def p9(a, b, c):
    d = laws()
    f = lambda i: f"{p9_term(d[i]['lhs'])} = {p9_term(d[i]['rhs'])}."
    return f"formulas(assumptions).\n{f(a)}\n{f(b)}\nend_of_list.\nformulas(goals).\n{f(c)}\nend_of_list.\n"


def szs(out):
    m = re.search(r"SZS status (\w+)", out)
    return m.group(1) if m else None


def stop_epoch():
    try:
        return float(open("stop_epoch.txt").read())
    except (OSError, ValueError):
        return None


def run_one(prover, T, a, b, c):
    st_ep = stop_epoch()
    if st_ep is not None and time.time() > st_ep:
        return None
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        if prover in ("e", "esched", "vampire"):
            p = os.path.join(td, "p.p")
            open(p, "w").write(tptp(a, b, c))
            if prover in ("e", "esched"):
                mode = "--auto" if prover == "e" else "--auto-schedule"
                cmd = ["eprover", mode, f"--cpu-limit={T}", "--proof-object", "-s", p]
            else:
                cmd = ["vampire", "--mode", "casc", "-t", f"{T}s", "--proof", "tptp", p]
            try:
                r = subprocess.run(cmd, capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=T + 30)
                out = r.stdout + r.stderr
            except subprocess.TimeoutExpired as e:
                out = (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
            st = szs(out) or "Unknown"
            if st in ("Theorem", "Unsatisfiable", "ContradictoryAxioms"):
                status = "Theorem"
            elif st in ("CounterSatisfiable", "Satisfiable"):
                status = "CounterSatisfiable"
            else:
                status = "Unknown"
            rec = dict(a=a, b=b, c=c, prover=prover, T=T, status=status, szs=st, secs=round(time.time() - t0, 3), host=HOST)
            if status == "Theorem":
                rec["proof"] = out[-200000:]
            return rec
        else:
            p = os.path.join(td, "p.in")
            open(p, "w").write(p9(a, b, c))
            lo, hi = os.environ.get("MACE4_SIZES", "5-8").split("-")  # e.g. MACE4_SIZES=9-16
            cmd = ["mace4", "-n", lo, "-N", hi, "-t", str(T), "-f", p]
            try:
                r = subprocess.run(cmd, capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=T + 30)
                out = r.stdout
            except subprocess.TimeoutExpired:
                out = ""
            label = "mace4" if (lo, hi) == ("5", "8") else f"mace4-{lo}-{hi}"
            rec = dict(a=a, b=b, c=c, prover=label, T=T, secs=round(time.time() - t0, 3), host=HOST)
            m = re.search(r"interpretation\(\s*(\d+),.*?function\(\*\(_,_\),\s*\[([\d,\s]+)\]\)", out, re.S)
            if m:
                n = int(m.group(1))
                vals = [int(x) for x in m.group(2).replace("\n", " ").split(",")]
                rec["status"] = "CounterModel"
                rec["model"] = [vals[i * n:(i + 1) * n] for i in range(n)]
            else:
                rec["status"] = "Unknown"
                # Mace4's exit reason: "exhausted" = sizes 5..8 searched completely, no model exists there;
                # "max_seconds" = time limit hit; "" = killed or no output
                e = re.search(r"exit \((\w+)\)", out)
                rec["exit"] = e.group(1) if e else ""
            return rec


def main():
    if sys.argv[1] == "tptp":
        print(tptp(*map(int, sys.argv[2:5])), end="")
        return
    if sys.argv[1] == "p9":
        print(p9(*map(int, sys.argv[2:5])), end="")
        return
    _, _, prover, T, jobs, facts, outp = sys.argv
    T, jobs = int(T), int(jobs)
    todo = []
    for line in open(facts):
        x = line.split()
        if len(x) >= 3:
            todo.append(tuple(map(int, x[:3])))
    done = set()
    if os.path.exists(outp):
        for line in open(outp):
            r = json.loads(line)
            if r["prover"] == prover and r["T"] == T:
                done.add((r["a"], r["b"], r["c"]))
    todo = [f for f in todo if f not in done]
    if os.path.exists("shuffle_seed.txt"):
        import random
        random.Random(int(open("shuffle_seed.txt").read())).shuffle(todo)
    laws()
    t0 = time.time()
    n = 0
    with open(outp, "a") as fo, ThreadPoolExecutor(jobs) as ex:
        for rec in ex.map(lambda f: run_one(prover, T, *f), todo):
            if rec is None:
                continue
            fo.write(json.dumps(rec) + "\n")
            fo.flush()
            n += 1
            if n % 200 == 0:
                print(f"{n}/{len(todo)} {time.time() - t0:.0f}s", flush=True)
    print(f"done {n} in {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
