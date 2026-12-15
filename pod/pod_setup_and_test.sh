#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Runs on the GPU pod, in /root/job. Builds, tests against CPU-reference outputs, records versions.
set -euo pipefail
export PATH=/usr/local/cuda/bin:$PATH
cd /root/job
mkdir -p out logs
{
  echo "date_utc: $(date -u +%FT%TZ)"
  echo "nvidia_smi: $(nvidia-smi --query-gpu=name,driver_version,memory.total --format=csv,noheader)"
  echo "nvcc: $(nvcc --version | tail -2 | tr '\n' ' ')"
  echo "gxx: $(g++ --version | head -1)"
  echo "os: $(. /etc/os-release; echo $PRETTY_NAME)"
  echo "cpu: $(nproc) vCPU, $(free -g | awk '/Mem:/{print $2}') GiB RAM"
  echo "image_env_CUDA_VERSION: ${CUDA_VERSION:-unset}"
} > logs/pod_manifest.txt
cat logs/pod_manifest.txt
nvcc -O3 -std=c++17 -arch=sm_89 -lineinfo -Xptxas -v -Ibuild -Isrc src/sweep_gpu.cu -o sweep_gpu 2> logs/ptxas.txt
grep -E "registers|spill|lmem|stack" logs/ptxas.txt | head -8 || true
g++ -O3 -std=c++17 -pthread -Ibuild -Isrc src/cpu_ref.cpp -o cpu_ref
g++ -O2 -std=c++17 -Ibuild -Isrc tests/test_core.cpp -o test_core && ./test_core

check() {  # $1 = name, $2 = expected file
  ./cpu_ref merge out/$1.merged.bin out/$1.part*.bin > /dev/null
  a=$(sha256sum out/$1.merged.bin | cut -d' ' -f1); b=$(sha256sum "$2" | cut -d' ' -f1)
  if [ "$a" = "$b" ]; then echo "TEST $1 PASS ($a)"; else echo "TEST $1 FAIL gpu=$a cpu=$b"; exit 1; fi
}
./sweep_gpu 2 0 16 16 out/t_n2 | tail -1
check t_n2 expected/n2_full.bin
./sweep_gpu 3 0 19683 16 out/t_n3 | tail -1
check t_n3 expected/n3_full.bin
./sweep_gpu 4 2147483648 2151677952 20 out/t_n4 | tail -1
check t_n4 expected/n4_full_2147483648_4194304.bin
# spill path: small table + small chunks force several mid-run spills; merged result must still match
SWEEP_CHUNK_LOG2=20 ./sweep_gpu 4 2147483648 2151677952 15 out/t_n4s | grep -c spill
check t_n4s expected/n4_full_2147483648_4194304.bin
echo ALL_TESTS_PASSED
