#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Second-stage prover passes on the pod, replacing passes C/D of prover_run.sh after their yield was measured at ~0
# (E 60 s: 0 proved of the first 73+; Vampire 60 s: 0 of 20). Same facts file and result files (restartable).
#   C1: E --auto-schedule 60 s and Vampire 60 s on every open sample (non-collapse) fact
#   C2: both provers, 60 s, on one random subset of 1,000 open collapse facts (seed 20261213)
#   C3: both provers, 600 s, on 12 sample + 12 collapse facts still open after C1/C2 (seed 20261213)
set -uo pipefail
cd "${JOBDIR:-/root/job}"
export PROVE_HOST=${PROVE_HOST:-pod}
PY=${PY:-python3}; J=${JOBS:-24}
rm -f shuffle_seed.txt   # subsets below are drawn explicitly
S() { $PY -I src/summarize.py facts/all.tsv res/$1 res/raw_*.jsonl > res/$1.summary.txt || { cat res/$1.summary.txt; echo "summarize failed, stopping"; exit 1; }; head -8 res/$1.summary.txt; }
awk '$7 != "collapse"' res/s2.open.tsv > res/c1_facts.tsv
awk '$7 == "collapse"' res/s2.open.tsv | $PY -I -c "
import sys, random
L = sys.stdin.read().split('\n')[:-1]
random.Random(20261213).shuffle(L)
print('\n'.join(L[:1000]))" > res/c2_facts.tsv
wc -l res/c1_facts.tsv res/c2_facts.tsv
echo "== $(date -u +%T) C1: sample open, E 60 s + Vampire 60 s"
$PY -I src/prove.py run esched 60 $J res/c1_facts.tsv res/raw_e60.jsonl | tail -1
$PY -I src/prove.py run vampire 60 $J res/c1_facts.tsv res/raw_v60.jsonl | tail -1
echo "== $(date -u +%T) C2: 1,000 random open collapse facts, E 60 s + Vampire 60 s"
$PY -I src/prove.py run esched 60 $J res/c2_facts.tsv res/raw_e60.jsonl | tail -1
$PY -I src/prove.py run vampire 60 $J res/c2_facts.tsv res/raw_v60.jsonl | tail -1
S s3
cat res/c1_facts.tsv res/c2_facts.tsv > res/c12_facts.tsv
$PY -I src/summarize.py res/c12_facts.tsv res/c12 res/raw_*.jsonl > res/c12.summary.txt; cat res/c12.summary.txt
$PY -I -c "
import random
L = open('res/c12.open.tsv').read().split('\n')[:-1]
s = [l for l in L if l.split()[-1] != 'collapse']; c = [l for l in L if l.split()[-1] == 'collapse']
r = random.Random(20261213); out = r.sample(s, min(12, len(s))) + r.sample(c, min(12, len(c)))
open('res/c3_facts.tsv', 'w').write(''.join(l + '\n' for l in out))"
echo "== $(date -u +%T) C3: 24 survivors, E 600 s + Vampire 600 s"
$PY -I src/prove.py run esched 600 $J res/c3_facts.tsv res/raw_e600.jsonl | tail -1
$PY -I src/prove.py run vampire 600 $J res/c3_facts.tsv res/raw_v600.jsonl | tail -1
S s4
echo "== $(date -u +%T) stage 2 done"
