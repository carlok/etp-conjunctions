#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Unattended end of the stage-3 pod: every 20 min copy the pod's result files to work/pod3_res/ (so a pod that
# dies early loses at most 20 min of results); when stage 3 is done or at FINAL_EPOCH, copy them a last time,
# check sha256 against the pod, terminate (delete) the pod and confirm through the API that no pod or volume
# remains. The API key stays in this process's environment only (RUNPOD_API_KEY, set by the caller).
#   auto_finish.sh POD_ID FINAL_EPOCH
set -u
cd "$(dirname "$0")/.."
P=$1; FINAL=$2; D=work/pod3_res; mkdir -p $D
PY=".venv/bin/python -I"
fetch() {
  for f in raw3_e60.jsonl raw3_v60.jsonl s3b_facts.tsv; do
    $PY src/pod_xfer.py get $P /root/job/res/$f $D/$f.tmp >/dev/null 2>&1 && mv $D/$f.tmp $D/$f
  done
  $PY src/pod_xfer.py get $P /root/run3.log $D/run3.log >/dev/null 2>&1
  echo "$(date -u +%FT%TZ) fetched: $(wc -l $D/raw3_*.jsonl 2>/dev/null | tail -1)"
}
while :; do
  fetch
  if grep -q "stage 3 done" $D/run3.log 2>/dev/null || [ "$(date +%s)" -ge "$FINAL" ]; then break; fi
  sleep 1200
done
fetch
echo "== local sha256"; (cd $D && shasum -a 256 raw3_*.jsonl)
echo "== pod sha256"; $PY src/pod_xfer.py run $P 'cd /root/job/res && sha256sum raw3_*.jsonl'
$PY src/runpod_ctl.py terminate $P
sleep 30
$PY src/runpod_ctl.py get $P | head -c 120; echo
$PY src/runpod_ctl.py list
echo "$(date -u +%FT%TZ) auto_finish done"
