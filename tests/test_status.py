#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Tests for src/summarize.py and src/strongest_status.py on tiny hand-made inputs.

  .venv/bin/python -I tests/test_status.py
"""
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PY = sys.executable


def run(script, *args, cwd):
    return subprocess.run([PY, "-I", os.path.join(ROOT, "src", script), *args], cwd=cwd,
                          capture_output=True, text=True)


def write(d, name, text):
    with open(os.path.join(d, name), "w") as f:
        f.write(text)


def jl(*recs):
    return "".join(json.dumps(r) + "\n" for r in recs)


def test_summarize(d):
    write(d, "facts.tsv", "1 2 3 0 0 1\n4 5 6 0 0 1\n7 8 9 0 0 1\n10 11 12 0 0 1\n")
    write(d, "r1.jsonl", jl(
        dict(a=1, b=2, c=3, prover="e", T=2, status="Theorem", secs=0.1),                 # no proof object
        dict(a=4, b=5, c=6, prover="mace4", T=5, status="CounterModel", model=[[0, 1], [1, 0]], secs=0.1),
        dict(a=7, b=8, c=9, prover="mace4", T=5, status="Unknown", exit="exhausted", secs=0.1)))
    write(d, "r2.jsonl", jl(
        dict(a=1, b=2, c=3, prover="e", T=2, status="Theorem", secs=0.1, proof="PROOF")))  # replaces the first
    r = run("summarize.py", "facts.tsv", "s", "r1.jsonl", "r2.jsonl", cwd=d)
    assert r.returncode == 0, r.stdout + r.stderr
    st = [l.split() for l in open(os.path.join(d, "s.status.tsv"))]
    assert [x[3] for x in st] == ["proved", "refuted", "open", "open"], st
    assert st[2][4] == "mace4:5:Unknown/exhausted", st[2]
    assert st[3][4] == "untried", st[3]
    pr = [json.loads(l) for l in open(os.path.join(d, "s.proofs.jsonl"))]
    assert pr[0]["proof"] == "PROOF", pr
    # a proof and a countermodel for the same fact must stop the run
    write(d, "r3.jsonl", jl(dict(a=4, b=5, c=6, prover="e", T=2, status="Theorem", secs=0.1, proof="X")))
    r = run("summarize.py", "facts.tsv", "s2", "r1.jsonl", "r3.jsonl", cwd=d)
    assert r.returncode == 1 and "CONTRADICTION" in r.stdout, r.stdout


def test_strongest(d):
    # strongest facts (repA repB repC baseA baseB)
    write(d, "map.tsv", "\n".join([
        "10 20 30 1 2",    # base proved -> proved
        "11 21 30 1 2",    # attacked directly and open, base proved -> proved
        "12 22 31 3 4",    # base refuted -> base-refuted
        "13 23 31 13 23",  # its own base, attacked directly, refuted -> refuted
        "14 24 32 5 6",    # nothing attacked -> untried
        "15 25 2 15 25",   # collapse, open
    ]) + "\n")
    write(d, "base.tsv", "1 2 30 proved e-2s\n3 4 31 refuted model5\n13 23 31 refuted model6\n15 25 2 open x\n")
    write(d, "direct.tsv", "11 21 30 open x\n")
    r = run("strongest_status.py", "map.tsv", "out.tsv", "base.tsv", "direct.tsv", cwd=d)
    assert r.returncode == 0, r.stdout + r.stderr
    got = [l.split()[5] for l in open(os.path.join(d, "out.tsv"))]
    assert got == ["proved", "proved", "base-refuted", "refuted", "untried", "open"], got
    assert "collapse open 1" in r.stdout, r.stdout
    # a refuted strongest fact whose base fact is proved is a conflict
    write(d, "bad.tsv", "10 20 30 refuted model5\n")
    r = run("strongest_status.py", "map.tsv", "out2.tsv", "base.tsv", "bad.tsv", cwd=d)
    assert r.returncode == 1 and "CONFLICT" in r.stdout, r.stdout


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        test_summarize(d)
        test_strongest(d)
    print("test_status: PASS")
