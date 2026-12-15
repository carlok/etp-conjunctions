#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Assemble release/ from the data produced by the commands in LOG.md, then write SHA256SUMS.
# Usage: src/make_release.sh   (run from the project root)
set -euo pipefail
cd "$(dirname "$0")/.."
R=release
mkdir -p $R/vectors $R/extra/families $R/census $R/census_refined $R/results
cp LICENSE $R/LICENSE
z() { zstd -q -19 -f "$1" -o "$2"; }
# law vectors (GPU sweep; checksums of the uncompressed files are in vectors/SHA256SUMS.bin)
cp data/gpu/n2_full.bin.zst data/gpu/n3_full.bin.zst data/gpu/n4_full.bin.zst $R/vectors/
cp data/gpu/SHA256SUMS $R/vectors/SHA256SUMS.bin
# extra magmas: ETP's (source, order, table, vector) and the structured families
cp data/extra_magmas.tsv $R/extra/etp_extra_magmas.tsv
# Mace4 -n 2 -N 14 inputs/outputs for 8 open collapse facts of order <= 3 (run by another session; see LOG.md)
mkdir -p $R/extra/peer_mace14 && cp work/peer_mace14/c_* $R/extra/peer_mace14/
for f in work/fam/ti5 work/fam/ti6 work/fam/ti7 work/fam/ti8 work/fam/affine5 work/fam/affine6 work/fam/affine7 \
         work/fam/affine8 work/fam/fg5 work/fam/affine9_64 work/fam/gfaffine; do
  z $f.tsv $R/extra/families/$(basename $f).tsv.zst
done
# census as specified (n = 2..4 plus ETP's extra magmas)
cp data/census_meta.txt data/classes.json $R/census/
cp data/census/rows_summary.txt $R/census/
z data/census/pairs_emergent.tsv $R/census/pairs_emergent.tsv.zst
z data/census/base_facts.tsv $R/census/base_facts.tsv.zst
cp data/census/order2_validation.json $R/census/
# census rerun with the families and every verified countermodel
cp data/census_refined/rows_summary.txt data/census_refined/census.log $R/census_refined/
cp data/census_refined/countermodel_vectors.hex $R/census_refined/
z data/census_refined/pairs_emergent.tsv $R/census_refined/pairs_emergent.tsv.zst
z data/census_refined/base_facts.tsv $R/census_refined/base_facts.tsv.zst
z data/census/descent_map.tsv $R/census/descent_map.tsv.zst
# prover results: minimal collapse guesses, the non-collapse sample, and every order <= 3 strongest guess
for p in collapse sample order3; do
  cp data/prove/$p.status.tsv data/prove/$p.open.tsv data/prove/$p.summary.txt $R/results/
  z data/prove/$p.proofs.jsonl $R/results/$p.proofs.jsonl.zst
  z data/prove/$p.refutations.jsonl $R/results/$p.refutations.jsonl.zst
done
cp data/prove/facts_all.tsv $R/results/facts_attacked.tsv
cp data/prove/order3_strongest.tsv $R/results/order3_attacked.tsv
z data/prove/strongest_status.tsv $R/results/strongest_status.tsv.zst
cp data/prove/strongest_status.summary.txt $R/results/
cp data/prove/MANIFEST.txt $R/MANIFEST.txt
( cd $R && find . -type f ! -name SHA256SUMS | LC_ALL=C sort | sed 's#^\./##' | xargs shasum -a 256 > SHA256SUMS )
echo "release files: $(wc -l < $R/SHA256SUMS)"; du -sh $R
