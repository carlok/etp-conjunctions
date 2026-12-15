#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Full labelled sweep of all 4^16 order-4 tables in 16 segments of 2^28 (restartable), then merge.
set -euo pipefail
export PATH=/usr/local/cuda/bin:$PATH
cd /root/job; mkdir -p out/n4
for k in $(seq 0 15); do
  [ -f out/n4/seg$k.done ] && continue
  lo=$(( k * 268435456 )); hi=$(( lo + 268435456 ))
  ./sweep_gpu 4 $lo $hi 23 out/n4/seg$k > logs/seg$k.log 2>&1
  tail -1 logs/seg$k.log; touch out/n4/seg$k.done
done
./cpu_ref merge out/n4_full.bin out/n4/seg*.part*.bin | tee logs/merge_n4.txt
./sweep_gpu 2 0 16 16 out/n2 > logs/n2.log && ./cpu_ref merge out/n2_full.bin out/n2.part*.bin
./sweep_gpu 3 0 19683 16 out/n3 > logs/n3.log && ./cpu_ref merge out/n3_full.bin out/n3.part*.bin
sha256sum out/n2_full.bin out/n3_full.bin out/n4_full.bin | tee out/SHA256SUMS
echo FULL_DONE
