#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Stage 4 on the pod (2026-12-15): Vampire --mode casc 60 s on every open fact that no Vampire 60 s run has tried
# (facts/stage4.tsv). Seeded random order; no new problem after the Unix time in stop_epoch.txt. Restartable.
set -uo pipefail
cd "${JOBDIR:-/root/job}"
export PROVE_HOST=${PROVE_HOST:-pod}
PY=${PY:-python3}; J=${JOBS:-24}
echo 20261215 > shuffle_seed.txt
echo "== $(date -u +%T) S4: Vampire 60 s on $(wc -l < facts/stage4.tsv) facts"
$PY -I src/prove.py run vampire 60 $J facts/stage4.tsv res/raw4_v60.jsonl | tail -1
echo "== $(date -u +%T) stage 4 done"
