#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Merge prover records into one final status per fact.

  summarize.py FACTS OUTPREFIX RESULTS.jsonl [RESULTS.jsonl ...]

FACTS: lines "A B C [extra fields]" (the fact list that was attacked; extra fields are carried to the output).
Final status per fact, from all records for it:
  proved      some record has status Theorem (E or Vampire proof kept in the record)
  refuted     a verified finite countermodel (CounterModel) or a saturation (CounterSatisfiable, E or Vampire)
  open        neither
A fact with both a proof and a countermodel is a contradiction and stops the script (it would mean a bug).
Writes OUTPREFIX.status.tsv  (A B C status method extra...)
       OUTPREFIX.proofs.jsonl (one record per proved fact: a b c prover T secs proof)
       OUTPREFIX.refutations.jsonl (one per refuted fact: a b c method model|null via)
       OUTPREFIX.open.tsv     (the open facts, same columns as FACTS)
and prints counts by status and method (and by the 4th extra field when present, e.g. a support bucket).
"""
import collections
import json
import sys


def main():
    facts_p, pre, res = sys.argv[1], sys.argv[2], sys.argv[3:]
    facts, extra = [], {}
    for line in open(facts_p):
        x = line.split()
        if len(x) >= 3:
            f = tuple(map(int, x[:3]))
            if f not in extra:
                facts.append(f)
                extra[f] = x[3:]
    proof, refut, tried = {}, {}, collections.defaultdict(list)
    for p in res:
        for line in open(p):
            r = json.loads(line)
            f = (r["a"], r["b"], r["c"])
            if f not in extra:
                continue
            tried[f].append(f'{r["prover"]}:{r["T"]}:{r["status"]}' + (f'/{r["exit"]}' if r.get("exit") else ""))
            if r["status"] == "Theorem" and (f not in proof or (not proof[f].get("proof") and r.get("proof"))):
                proof[f] = r  # first proof wins, but a record with a proof object replaces one without
            elif r["status"] == "CounterModel" and (f not in refut or refut[f]["status"] != "CounterModel"):
                refut[f] = r
            elif r["status"] == "CounterSatisfiable" and f not in refut:
                refut[f] = r
    clash = [f for f in proof if f in refut and refut[f]["status"] == "CounterModel"]
    if clash:
        print("CONTRADICTION proof and countermodel:", clash[:10])
        sys.exit(1)
    sat_vs_proof = [f for f in proof if f in refut]
    if sat_vs_proof:
        print("CONTRADICTION proof and saturation:", sat_vs_proof[:10])
        sys.exit(1)
    cnt = collections.Counter()
    by_extra = collections.Counter()
    with open(pre + ".status.tsv", "w") as fs, open(pre + ".proofs.jsonl", "w") as fp, \
            open(pre + ".refutations.jsonl", "w") as fr, open(pre + ".open.tsv", "w") as fo:
        for f in facts:
            ex = extra[f]
            if f in proof:
                r = proof[f]
                st, meth = "proved", f'{r["prover"]}-{r["T"]}s'
                fp.write(json.dumps(dict(a=f[0], b=f[1], c=f[2], prover=r["prover"], T=r["T"], secs=r["secs"],
                                         proof=r.get("proof"))) + "\n")
            elif f in refut:
                r = refut[f]
                st = "refuted"
                meth = f'model{len(r["model"])}' if r["status"] == "CounterModel" else f'{r["prover"]}-saturation'
                if r["prover"] == "mace4-propagated":
                    meth += "-propagated"
                fr.write(json.dumps(dict(a=f[0], b=f[1], c=f[2], method=meth, prover=r["prover"],
                                         model=r.get("model"), via=r.get("via"))) + "\n")
            else:
                st, meth = "open", ";".join(sorted(set(tried[f]))) or "untried"
                fo.write(" ".join(map(str, f + tuple(ex))) + "\n")
            fs.write(" ".join(map(str, f)) + f" {st} {meth} " + " ".join(ex) + "\n")
            cnt[st] += 1
            m = meth.split("-")[0] if st != "open" else "open"
            if st == "refuted" and meth.startswith("model"):
                m = "model"
            cnt[(st, m)] += 1
            if len(ex) >= 4:
                by_extra[(ex[3], st)] += 1
    print("facts", len(facts))
    for k, v in sorted(cnt.items(), key=lambda kv: str(kv[0])):
        print(k, v)
    for k, v in sorted(by_extra.items()):
        print("bucket", k, v)


if __name__ == "__main__":
    main()
