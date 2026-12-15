#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# Cross-check family_sweep vectors against the tree-walking evaluator (cpu_ref eval --generic).
set -e
d=$(mktemp -d)
for spec in "ti 5" "ti 6" "affine 7" "affine 8" "fg 4"; do
  set -- $spec
  build/family_sweep $1 $2 4 $d/x > /dev/null
  awk -F'\t' '{print $1, $4}' $d/x.tsv | build/cpu_ref eval --generic > $d/ref.hex
  awk -F'\t' '{print $5}' $d/x.tsv > $d/got.hex
  if cmp -s $d/ref.hex $d/got.hex; then echo "PASS $spec ($(wc -l < $d/got.hex | tr -d ' ') vectors)"; else echo "FAIL $spec"; exit 1; fi
done
rm -rf $d
