#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Runs on the prover pod (Ubuntu 22.04). Installs pinned provers and builds the evaluator.
#   E 3.5.13: GitHub archive of tag E-3.5.13 = commit 6b40ec873c0b9afdc768c19e0536992554780443 (the commit the Mac's
#   eprover reports; the E.tgz on E's site moved to 3.5.16 on 2026-12-12),
#   Vampire 5.1.0 official Linux x64 release binary (sha256 from the GitHub release metadata),
#   Prover9/Mace4 LADR 2009-11A source tarball (the one Homebrew builds; Ubuntu 22.04 has no prover9 package).
set -euo pipefail
export DEBIAN_FRONTEND=noninteractive
cd /root/job
apt-get install -y -qq build-essential wget unzip python3 python3-numpy > /dev/null
mkdir -p /root/tools && cd /root/tools
rm -rf E E.tgz
wget -q -O E-3.5.13.tar.gz https://github.com/eprover/eprover/archive/6b40ec873c0b9afdc768c19e0536992554780443.tar.gz
sha256sum E-3.5.13.tar.gz
tar xzf E-3.5.13.tar.gz && cd eprover-6b40ec873c0b9afdc768c19e0536992554780443
./configure --bindir=/usr/local/bin > /dev/null && make -j24 > /root/tools/e_build.log 2>&1 && make install > /dev/null
cd /root/tools
wget -q https://github.com/vprover/vampire/releases/download/v5.1.0/vampire-Linux-X64.zip
echo "495828dc76cb17a27080d62dedce755e46de96f47f06f5f0ad4be9cdaf6f968f  vampire-Linux-X64.zip" | sha256sum -c
unzip -q -o vampire-Linux-X64.zip -d vamp && install -m 755 "$(find vamp -type f -name 'vampire*' | head -1)" /usr/local/bin/vampire
cd /root/tools
wget -q https://www.cs.unm.edu/~mccune/prover9/download/LADR-2009-11A.tar.gz
echo "c32bed5807000c0b7161c276e50d9ca0af0cb248df2c1affb2f6fc02471b51d0  LADR-2009-11A.tar.gz" | sha256sum -c
tar xzf LADR-2009-11A.tar.gz && cd LADR-2009-11A
# only mace4 is used; prover9's link step fails on Ubuntu 22.04 (missing -lm), so its failure is tolerated
make all CC="gcc -fcommon" > /root/tools/ladr_build.log 2>&1 || true
install -m 755 bin/mace4 /usr/local/bin/
cd /root/job
g++ -O3 -std=c++17 -pthread -Ibuild -Isrc -o build/cpu_ref src/cpu_ref.cpp
{
  echo "host: $(hostname)  nproc: $(nproc)  $(grep -m1 'model name' /proc/cpuinfo)"
  echo "mem: $(free -g | awk '/Mem/{print $2}') GB"
  eprover --version | head -1; echo "E source: github.com/eprover/eprover tag E-3.5.13 = commit 6b40ec873c0b9afdc768c19e0536992554780443"
  vampire --version | head -1
  mace4 < /dev/null 2>&1 | grep -m1 -i version
  python3 -V; python3 -c 'import numpy; print("numpy", numpy.__version__)'
  g++ --version | head -1
  grep PRETTY_NAME /etc/os-release
} | tee /root/job/pod_manifest.txt
# smoke test: 55 ∧ 100 ⊨ E4 with both provers, and the evaluator on a 2-element table
python3 -I src/prove.py tptp 55 100 4 > /tmp/t.p
eprover --auto --cpu-limit=10 -s /tmp/t.p | grep "SZS status"
vampire --mode casc -t 10s /tmp/t.p | grep "SZS status" | head -1
echo "2 0 1 1 0" | build/cpu_ref eval --generic | head -c 16; echo
echo setup-done
