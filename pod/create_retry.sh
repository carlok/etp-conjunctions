#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Retry creating the authorized pod (community RTX 4090) until it succeeds or MAX_MIN minutes pass.
# Writes the pod id to OUT_ID_FILE. Needs RUNPOD_API_KEY in the environment (never printed).
# Usage: pod/create_retry.sh PUBKEY OUT_ID_FILE MAX_MIN [DEADLINE_H STOP_H NAME]  (defaults 3 6 gpu-sweep)
set -u
PUB=$1; OUT=$2; MAX=$3; DLH=${4:-3}; STH=${5:-6}; NAME=${6:-gpu-sweep}
cd "$(dirname "$0")/.."
end=$(( $(date +%s) + MAX * 60 ))
B=$(mktemp)
while [ "$(date +%s)" -lt "$end" ]; do
  .venv/bin/python -I pod/make_pod_body.py "$PUB" "$DLH" "$STH" "$B" "$NAME" > /dev/null
  res=$(.venv/bin/python -I src/runpod_ctl.py create "$B")
  if echo "$res" | grep -q '^HTTP 20[01]'; then
    echo "$(date -u +%FT%TZ) created: $res"
    echo "$res" | .venv/bin/python -I -c 'import sys,json; print(json.loads(sys.stdin.read().split(" ",2)[2])["id"])' > "$OUT"
    rm -f "$B"; exit 0
  fi
  echo "$(date -u +%FT%TZ) not yet: $(echo "$res" | head -c 160)"
  sleep 120
done
rm -f "$B"; echo "gave up after $MAX minutes"; exit 1
