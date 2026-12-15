#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Countermodel search with propagation.

  refute_loop.py FACTS OUT.jsonl T JOBS BATCH [--models JSONL ...]

FACTS: lines "A B C ..." (ETP law ids; only the first three fields are read).
Runs Mace4 (sizes 5..8, T seconds) on pending facts, BATCH at a time, JOBS in parallel.
Each model found is evaluated on all 4,694 laws by the tree-walking evaluator (`build/cpu_ref eval --generic`);
the record is kept only if A and B hold and C fails. After each batch, every still-pending fact that some
model refutes (A, B hold, C fails) is closed too, with that model ("prover": "mace4-propagated", "via": source fact).
--models JSONL: earlier CounterModel records whose models are used for propagation from the start.
Restartable: facts already in OUT.jsonl are skipped.
"""
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import prove  # noqa: E402

CPU_REF = os.path.join(HERE, "..", "build", "cpu_ref")
NL = 4694


def vectors(models):
    """models: list of square tables -> list of hex strings."""
    if not models:
        return []
    inp = "".join(f"{len(m)} " + " ".join(str(x) for row in m for x in row) + "\n" for m in models)
    out = subprocess.run([CPU_REF, "eval", "--generic"], input=inp, capture_output=True, text=True, check=True).stdout.split()
    assert len(out) == len(models)
    return out


def bits(hexes):
    """hex vectors -> bool array [M, NL+1], column k = law E_k."""
    w = np.array([[int(h[8 * i:8 * i + 8], 16) for i in range(len(h) // 8)] for h in hexes], dtype=np.uint64)
    b = np.zeros((len(hexes), NL + 1), dtype=bool)
    for k in range(1, NL + 1):
        i = k - 1
        b[:, k] = (w[:, i // 32] >> np.uint64(i % 32)) & np.uint64(1) == 1
    return b


def main():
    args = sys.argv[1:]
    prior = []
    if "--models" in args:
        j = args.index("--models")
        prior = args[j + 1:]
        args = args[:j]
    facts_p, outp, T, jobs, batch = args[0], args[1], int(args[2]), int(args[3]), int(args[4])
    facts, seen = [], set()
    for line in open(facts_p):
        x = line.split()
        if len(x) >= 3:
            f = tuple(map(int, x[:3]))
            if f not in seen:
                seen.add(f)
                facts.append(f)
    done = set()
    models, hexes, srcs = [], [], []
    if os.path.exists(outp):
        for line in open(outp):
            r = json.loads(line)
            done.add((r["a"], r["b"], r["c"]))
            if r["status"] == "CounterModel" and r["prover"].startswith("mace4") and r["prover"] != "mace4-propagated":
                models.append(r["model"]); hexes.append(r["vec"]); srcs.append((r["a"], r["b"], r["c"]))
    for p in prior:
        for line in open(p):
            r = json.loads(line)
            if r.get("status") == "CounterModel" and "model" in r:
                models.append(r["model"]); srcs.append((r["a"], r["b"], r["c"]))
                hexes.append(None)
    miss = [i for i, h in enumerate(hexes) if h is None]
    for i, h in zip(miss, vectors([models[i] for i in miss])):
        hexes[i] = h
    pending = [f for f in facts if f not in done]
    fo = open(outp, "a")
    stats = dict(mace4_model=0, mace4_unknown=0, propagated=0, rejected=0)

    def propagate(mi_lo):
        nonlocal pending
        if mi_lo >= len(hexes) or not pending:
            return
        B = bits(hexes[mi_lo:])
        P = np.array(pending, dtype=np.int64)
        keep = []
        step = 20000
        for s in range(0, len(P), step):
            Q = P[s:s + step]
            hit = B[:, Q[:, 0]] & B[:, Q[:, 1]] & ~B[:, Q[:, 2]]
            anyhit = hit.any(axis=0)
            first = hit.argmax(axis=0)
            for q, h, m in zip(Q, anyhit, first):
                f = tuple(int(x) for x in q)
                if h:
                    mi = mi_lo + int(m)
                    rec = dict(a=f[0], b=f[1], c=f[2], prover="mace4-propagated", T=T, status="CounterModel",
                               model=models[mi], vec=hexes[mi], via=list(srcs[mi]))
                    fo.write(json.dumps(rec) + "\n")
                    stats["propagated"] += 1
                else:
                    keep.append(f)
        pending = keep
        fo.flush()

    propagate(0)
    t0 = time.time()
    while pending:
        cur, pending = pending[:batch], pending[batch:]
        with ThreadPoolExecutor(jobs) as ex:
            res = [r for r in ex.map(lambda f: prove.run_one("mace4", T, *f), cur) if r is not None]
        found = [r for r in res if r["status"] == "CounterModel"]
        hx = vectors([r["model"] for r in found])
        mi_lo = len(hexes)
        hb = bits(hx) if hx else None
        for j, (r, h) in enumerate(zip(found, hx)):
            ok = hb[j, r["a"]] and hb[j, r["b"]] and not hb[j, r["c"]]
            if ok:
                r["vec"] = h
                models.append(r["model"]); hexes.append(h); srcs.append((r["a"], r["b"], r["c"]))
                stats["mace4_model"] += 1
            else:
                r["status"] = "Error"
                r["error"] = "model failed independent check"
                stats["rejected"] += 1
        for r in res:
            if r["status"] == "Unknown":
                stats["mace4_unknown"] += 1
            fo.write(json.dumps(r) + "\n")
        fo.flush()
        propagate(mi_lo)
        print(f"{time.time() - t0:.0f}s pending={len(pending)} {stats}", flush=True)
    print("done", stats, flush=True)


if __name__ == "__main__":
    main()
