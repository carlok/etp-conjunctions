#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Merge every prover result file (Mac and pod) into the final per-set summaries, check every countermodel,
# and compute the status of every strongest guess.
# Usage: src/final_summaries.sh OUTDIR     (run from the project root; data/prove for the release)
set -euo pipefail
cd "$(dirname "$0")/.."
O=${1:-data/prove}
mkdir -p "$O"
# result files, Mac first (their E records carry proof objects; the pod's seeded copies do not).
# work/peer_mace14*.jsonl: Mace4 -n 2 -N 14 -t 90 run by another session on the 8 open collapse base facts of
# order <= 3 (inputs/outputs in work/peer_mace14/), plus the open facts its two size-13 models refute.
R=(work/collapse_e2.jsonl work/sample_e2.jsonl work/pilot_c_e2.jsonl work/pilot_n_e2.jsonl work/pilot_unk_m5.jsonl
   work/sample_mace.jsonl work/vamp_probe.jsonl
   work/order3_e2.jsonl work/order3_family.jsonl work/order3_mace5.jsonl work/order3_mace5x.jsonl
   work/o3_probe48_e60.jsonl work/open_mace5x.jsonl
   work/peer_mace14.jsonl work/peer_mace14_prop.jsonl
   work/pod_res/job/res/raw_e2.jsonl work/pod_res/job/res/raw_mace5.jsonl work/pod_res/job/res/raw_e60.jsonl
   work/pod_res/job/res/raw_v60.jsonl work/pod_res/job/res/raw_e600.jsonl work/pod_res/job/res/raw_v600.jsonl
   work/fam3.jsonl work/mace916.jsonl work/pod3_res/raw3_e60.jsonl work/pod3_res/raw3_v60.jsonl work/pod4_res/raw4_v60.jsonl)
for f in "${R[@]}"; do [ -s "$f" ] || { echo "missing $f"; exit 1; }; done
awk '$7=="collapse"' data/prove/facts_all.tsv > "$O/facts_collapse.tsv"
awk '$7!="collapse"' data/prove/facts_all.tsv > "$O/facts_sample.tsv"
for p in collapse sample; do
  .venv/bin/python -I src/summarize.py "$O/facts_$p.tsv" "$O/$p" "${R[@]}" > "$O/$p.summary.txt"
done
.venv/bin/python -I src/summarize.py data/prove/order3_strongest.tsv "$O/order3" "${R[@]}" > "$O/order3.summary.txt"
.venv/bin/python -I src/verify_models.py --hex-out "$O/countermodel_vectors.hex" "${R[@]}" > "$O/verify_models.txt"
cat "$O/verify_models.txt"
grep -q " failed 0 " "$O/verify_models.txt" || { echo "a countermodel failed verification"; exit 1; }
.venv/bin/python -I src/strongest_status.py data/census/descent_map.tsv "$O/strongest_status.tsv" \
  "$O/collapse.status.tsv" "$O/sample.status.tsv" "$O/order3.status.tsv" > "$O/strongest_status.summary.txt"
for p in collapse sample order3; do echo "== $p"; grep -v "^bucket" "$O/$p.summary.txt"; done
echo "== strongest"; grep -v "maxorder=" "$O/strongest_status.summary.txt"
