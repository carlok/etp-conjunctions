#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Runs on the prover pod: the prover passes over all facts in facts/all.tsv.
# Results accumulate in res/raw_*.jsonl (restartable: every pass skips facts it already has);
# res/sN.* are the merged summaries after pass N (src/summarize.py).
# Env (defaults are the pod run): JOBDIR=/root/job PY=python3 JOBS=30 TE=2 TM=5 TL=60
set -uo pipefail
cd "${JOBDIR:-/root/job}"
export PROVE_HOST=${PROVE_HOST:-pod}
PY=${PY:-python3}; J=${JOBS:-30}; TE=${TE:-2}; TM=${TM:-5}; TL=${TL:-60}
S() { $PY -I src/summarize.py facts/all.tsv res/$1 res/raw_*.jsonl > res/$1.summary.txt || { cat res/$1.summary.txt; echo "summarize failed, stopping"; exit 1; }; head -8 res/$1.summary.txt; }
mkdir -p res
echo "== $(date -u +%T) A: E --auto ${TE} s"; $PY -I src/prove.py run e $TE $J facts/all.tsv res/raw_e2.jsonl | tail -1; S s1
echo "== $(date -u +%T) B: Mace4 ${TM} s with propagation"; $PY -I src/refute_loop.py res/s1.open.tsv res/raw_mace5.jsonl $TM $J 1000 --models facts/pilot_models.jsonl | tail -1; S s2
echo "== $(date -u +%T) C: E --auto-schedule ${TL} s"; $PY -I src/prove.py run esched $TL $J res/s2.open.tsv res/raw_e60.jsonl | tail -1; S s3
echo "== $(date -u +%T) D: Vampire casc ${TL} s"; $PY -I src/prove.py run vampire $TL $J res/s3.open.tsv res/raw_v60.jsonl | tail -1; S s4
echo "== $(date -u +%T) passes A-D done"
