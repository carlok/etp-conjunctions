#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Stage 3 on the pod (2026-12-14): E --auto-schedule 60 s on every fact in facts/stage3.tsv, then Vampire 60 s on
# what E left open. Facts are tried in a seeded random order (shuffle_seed.txt); no new problem starts after the
# Unix time in stop_epoch.txt, so a cut run covers a random subset. Restartable (prove.py skips done facts).
set -uo pipefail
cd "${JOBDIR:-/root/job}"
export PROVE_HOST=${PROVE_HOST:-pod}
PY=${PY:-python3}; J=${JOBS:-24}
echo 20261214 > shuffle_seed.txt
echo "== $(date -u +%T) S3a: E --auto-schedule 60 s on $(wc -l < facts/stage3.tsv) facts"
$PY -I src/prove.py run esched 60 $J facts/stage3.tsv res/raw3_e60.jsonl | tail -1
$PY -I -c "
import json
done = {(r['a'], r['b'], r['c']) for r in map(json.loads, open('res/raw3_e60.jsonl')) if r['status'] in ('Theorem', 'CounterSatisfiable')}
out = [l for l in open('facts/stage3.tsv') if tuple(map(int, l.split()[:3])) not in done]
open('res/s3b_facts.tsv', 'w').write(''.join(out))
print('E resolved', len(done), 'left for Vampire', len(out))"
echo "== $(date -u +%T) S3b: Vampire 60 s on $(wc -l < res/s3b_facts.tsv) facts"
$PY -I src/prove.py run vampire 60 $J res/s3b_facts.tsv res/raw3_v60.jsonl | tail -1
echo "== $(date -u +%T) stage 3 done"
