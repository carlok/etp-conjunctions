#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Canonical-form sweep of all 4x4 tables on the CPU (independent cross-check of the GPU full sweep).
# Canonical tables (lex-smallest in their S4 orbit) have T[0][0] in {0,1}, so lex index < 2^31.
# Usage: src/cpu_canon_sweep.sh <cpu_ref> <outdir> <threads>
set -euo pipefail
B=$1; OUT=$2; TH=${3:-10}
mkdir -p "$OUT"
STEP=$((1 << 24))
for i in $(seq 0 127); do
  lo=$((i * STEP)); hi=$((lo + STEP))
  f=$(printf "%s/chunk_%03d.bin" "$OUT" "$i")
  [ -s "$f" ] && continue
  "$B" sweep 4 canon $lo $hi "$TH" "$f.tmp" && mv "$f.tmp" "$f"
done
"$B" merge "$OUT/n4_canon.bin" "$OUT"/chunk_*.bin
