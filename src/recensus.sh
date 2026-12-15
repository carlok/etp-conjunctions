#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# Rerun the census with every extra source of refuting magmas.
#   src/recensus.sh OUTDIR [EXTRA.hex ...]
# Always includes the n = 2, 3, 4 vectors and the ETP extra magmas; the arguments add more hex files
# (family sweeps, verified prover countermodels). Writes OUTDIR/{rows_summary.txt,pairs_emergent.tsv,base_facts.tsv,census.log}.
set -e
out=$1; shift
mkdir -p "$out"
args=""
for h in "$@"; do args="$args --hex $h"; done
build/census data/census_meta.txt "$out/rows_summary.txt" "$out/pairs_emergent.tsv" \
  --vec data/gpu/n2_full.bin --vec data/gpu/n3_full.bin --vec data/gpu/n4_full.bin \
  --hex build/extra_vectors.hex $args --frontier="$out/base_facts.tsv" | tee "$out/census.log"
awk '{n++; if ($3 == 2) c++} END {print "base_facts", n, "collapse", c, "noncollapse", n - c}' "$out/base_facts.tsv" | tee -a "$out/census.log"
