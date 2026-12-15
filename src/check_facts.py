#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Brute-force check of countermodel records on the three laws involved only.

  check_facts.py EQUATIONS.txt RESULTS.jsonl [MAX_ASSIGNMENTS]

For every CounterModel record (a, b, c, model), checks by direct evaluation over all assignments that laws
E_a and E_b hold in the table and E_c fails. Independent of cpu_ref and of the symbolic affine sweep (it
only shares the equation parser). Records whose laws need more than MAX_ASSIGNMENTS (default 2e9) are
reported as skipped. Prints counts and exits 1 if any record fails.
"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
import laws as lawmod  # noqa: E402


def variables(t, out):
    if isinstance(t, str):
        if t not in out:
            out.append(t)
    else:
        variables(t[0], out)
        variables(t[1], out)
    return out


def ev(t, T, env):
    if isinstance(t, str):
        return env[t]
    return T[ev(t[0], T, env), ev(t[1], T, env)]


def holds(d, T, limit):
    n = T.shape[0]
    vs = variables(d["rhs"], variables(d["lhs"], []))
    k = len(vs)
    if n ** k > limit:
        return None
    # loop over the first variable (or two) and vectorise the rest
    outer = 1 if k <= 4 else 2
    outer = min(outer, k)
    inner = k - outer
    grids = np.meshgrid(*[np.arange(n)] * inner, indexing="ij") if inner else []
    inner_vals = [g.ravel() for g in grids]
    size = n ** inner
    for o in np.ndindex(*([n] * outer)):
        env = {}
        for j in range(outer):
            env[vs[j]] = np.full(size, o[j])
        for j in range(inner):
            env[vs[outer + j]] = inner_vals[j]
        if not np.array_equal(ev(d["lhs"], T, env), ev(d["rhs"], T, env)):
            return False
    return True


def main():
    eqp, resp = sys.argv[1], sys.argv[2]
    limit = float(sys.argv[3]) if len(sys.argv) > 3 else 2e9
    L = {d["id"]: d for d in lawmod.parse_file(eqp)}
    ok = bad = skipped = 0
    cache = {}
    for line in open(resp):
        r = json.loads(line)
        if r.get("status") != "CounterModel":
            continue
        T = np.array(r["model"], dtype=np.int64)
        key = T.tobytes()
        res = []
        for law, want in ((r["a"], True), (r["b"], True), (r["c"], False)):
            ck = (key, law)
            if ck not in cache:
                cache[ck] = holds(L[law], T, limit)
            res.append(None if cache[ck] is None else cache[ck] == want)
        if None in res:
            skipped += 1
        elif all(res):
            ok += 1
        else:
            bad += 1
            print("FAIL", r["a"], r["b"], r["c"], len(r["model"]), res)
    print(f"checked {ok + bad} ok {ok} failed {bad} skipped {skipped}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
