#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Pack the prover job for the pod: code, law list, facts, and any results already computed locally.
# Usage: pod/make_prover_job.sh OUT.tgz FACTS_ALL.tsv PILOT_MODELS.jsonl [SEED_E2.jsonl ...]
set -euo pipefail
cd "$(dirname "$0")/.."
out=$1; facts=$2; models=$3; shift 3
T=$(mktemp -d)
mkdir -p $T/job/src $T/job/build $T/job/pod $T/job/facts $T/job/res $T/job/vendor/equational_theories/equational_theories/Generated/All4x4Tables/src
cp src/prove.py src/laws.py src/summarize.py src/refute_loop.py src/verify_models.py src/cpu_ref.cpp src/lawcore.h $T/job/src/
cp build/lawprog.h $T/job/build/
cp vendor/equational_theories/equational_theories/Generated/All4x4Tables/src/equations.txt $T/job/vendor/equational_theories/equational_theories/Generated/All4x4Tables/src/
cp pod/prover_setup.sh pod/prover_run.sh $T/job/pod/
cp "$facts" $T/job/facts/all.tsv
cp "$models" $T/job/facts/pilot_models.jsonl
if [ $# -gt 0 ]; then cat "$@" > $T/job/res/raw_e2.jsonl; fi
tar -C $T -czf "$out" job
rm -rf $T
ls -l "$out"
