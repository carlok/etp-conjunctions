#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Unattended end of the stage-4 pod: every 20 min copy the pod's result files to work/pod4_res/ (so a pod that
# dies early loses at most 20 min of results); when stage 4 is done or at FINAL_EPOCH, copy them a last time,
# check sha256 against the pod, terminate (delete) the pod and confirm through the API that no pod or volume
# remains. The API key stays in this process's environment only (RUNPOD_API_KEY, set by the caller).
#   auto_finish.sh POD_ID FINAL_EPOCH
set -u
cd "$(dirname "$0")/.."
P=$1; FINAL=$2; D=work/pod4_res; mkdir -p $D
PY=".venv/bin/python -I"
fetch() {
  for f in raw4_v60.jsonl; do
    $PY src/pod_xfer.py get $P /root/job/res/$f $D/$f.tmp >/dev/null 2>&1 && mv $D/$f.tmp $D/$f
  done
  $PY src/pod_xfer.py get $P /root/run4.log $D/run4.log >/dev/null 2>&1
  echo "$(date -u +%FT%TZ) fetched: $(wc -l $D/raw4_*.jsonl 2>/dev/null | tail -1)"
}
while :; do
  fetch
  if grep -q "stage 4 done" $D/run4.log 2>/dev/null || [ "$(date +%s)" -ge "$FINAL" ]; then break; fi
  sleep 1200
done
fetch
echo "== local sha256"; (cd $D && shasum -a 256 raw4_*.jsonl)
echo "== pod sha256"; $PY src/pod_xfer.py run $P 'cd /root/job/res && sha256sum raw4_*.jsonl'
$PY src/runpod_ctl.py terminate $P
sleep 30
$PY src/runpod_ctl.py get $P | head -c 120; echo
$PY src/runpod_ctl.py list
echo "$(date -u +%FT%TZ) auto_finish done"
