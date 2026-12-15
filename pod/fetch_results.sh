#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Snapshot the pod's results (res/, run.log, pod_manifest.txt) and copy them here through the exec API.
# Needs RUNPOD_API_KEY in the environment (never printed). Usage: pod/fetch_results.sh POD_ID OUTDIR
set -euo pipefail
cd "$(dirname "$0")/.."
POD=$1; OUT=$2
mkdir -p "$OUT"
.venv/bin/python -I src/pod_xfer.py run "$POD" 'cd /root && rm -f snap.tar.zst && tar cf - job/res run.log job/pod_manifest.txt 2>/dev/null | zstd -q -6 -T8 > snap.tar.zst && ls -l snap.tar.zst' | tail -2
.venv/bin/python -I src/pod_xfer.py get "$POD" /root/snap.tar.zst "$OUT/snap.tar.zst"
( cd "$OUT" && rm -rf job run.log && zstd -q -d -c snap.tar.zst | tar xf - && ls -l job/res | tail -n +2 | wc -l | xargs echo files: )
