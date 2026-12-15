#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Write data/prove/MANIFEST.txt: tool versions, ETP commit, machines. The pod part comes from the
# pod's own report (pod_manifest.txt, copied back from each pod).
# Usage: src/make_manifest.sh POD1_MANIFEST POD2_MANIFEST
set -euo pipefail
cd "$(dirname "$0")/.."
o=data/prove/MANIFEST.txt
{
  echo "# Manifest — ETP conjunction census (generated $(date -u +%FT%TZ) by src/make_manifest.sh)"
  echo
  echo "## Sources"
  echo "ETP repository: https://github.com/teorth/equational_theories"
  echo "ETP commit: $(git -C vendor/equational_theories rev-parse HEAD) ($(git -C vendor/equational_theories log -1 --format=%cs))"
  echo "ETP license: Apache-2.0"
  echo
  echo "## Local machine (CPU sweeps, census, provers before and after the pod)"
  echo "machine: $(sysctl -n machdep.cpu.brand_string), $(sysctl -n hw.ncpu) cores, $(( $(sysctl -n hw.memsize) / 1073741824 )) GB; $(sw_vers -productName) $(sw_vers -productVersion)"
  echo "compiler: $(clang++ --version | head -1)"
  echo "python: $(.venv/bin/python -V 2>&1); numpy $(.venv/bin/python -I -c 'import numpy; print(numpy.__version__)')"
  echo "E: $(eprover --version | head -1)"
  echo "Vampire: $(vampire --version | head -1)"
  echo "Mace4: $(mace4 < /dev/null 2>&1 | grep -m1 -i version)"
  echo "Prover9: $(prover9 < /dev/null 2>&1 | grep -m1 -i version)"
  echo "Z3: $(z3 --version)"
  echo "zstd: $(zstd --version)"
  echo
  echo "## GPU pod (law-vector sweep), Runpod community RTX 4090"
  cat "$1"
  echo
  echo "## Prover pod, Runpod community RTX 4090 host used for its CPUs (GPU unused)"
  cat "$2"
  echo "note: nproc and mem are the host's; the pod's cgroup quota was cpu.max 2380000/100000 (about 23.8 CPUs),"
  echo "      28 vCPU as listed by Runpod; prover jobs ran 24 at a time."
  echo
  echo "## Pods (all terminated; see LOG.md for times and cost)"
  echo "ruqwoerijlor2j  GPU sweep, 678 s"
  echo "3mv1inj5gty5fr  prover pod with 8 vCPU, terminated after 37 s unused"
  echo "mvkrjt0gnvthcz  prover pod, 2026-12-13 20:30:43Z to 23:11:00Z"
} > $o
echo "wrote $o"
