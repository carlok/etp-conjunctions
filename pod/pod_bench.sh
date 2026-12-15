#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Benchmark: 10^8 order-4 tables in 16 blocks of 6,250,000 spread over the index space.
set -euo pipefail
export PATH=/usr/local/cuda/bin:$PATH
cd /root/job; mkdir -p out/bench
tot=0
for k in $(seq 0 15); do
  lo=$(( k * 268435456 + 12345678 )); hi=$(( lo + 6250000 ))
  ./sweep_gpu 4 $lo $hi 21 out/bench/b$k | grep DONE | tee -a logs/bench.txt
done
awk '/DONE/{for(i=1;i<=NF;i++){split($i,a,"="); if(a[1]=="kernel_s") s+=a[2]; if(a[1]=="tables") t+=a[2]}} END{printf "BENCH tables=%d kernel_s=%.2f rate=%.4e tables/s extrapolated_full_n4_hours=%.3f\n", t, s, t/s, 4294967296/(t/s)/3600}' logs/bench.txt | tee -a logs/bench.txt
