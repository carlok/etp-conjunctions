#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Local safety net: terminate the pod once the epoch time in DEADLINE_FILE has passed.
# Exits when the pod no longer exists. Needs RUNPOD_API_KEY in the environment (never printed).
# Usage: pod/watchdog.sh POD_ID DEADLINE_FILE
set -u
POD=$1; DL=$2
cd "$(dirname "$0")/.."
while true; do
  st=$(.venv/bin/python -I src/runpod_ctl.py get "$POD" | head -c 12)
  case "$st" in "HTTP 404"*) echo "$(date -u +%FT%TZ) pod gone, watchdog exits"; exit 0;; esac
  if [ "$(date +%s)" -ge "$(cat "$DL")" ]; then
    echo "$(date -u +%FT%TZ) deadline passed, terminating $POD"
    .venv/bin/python -I src/runpod_ctl.py terminate "$POD"
  fi
  sleep 60
done
