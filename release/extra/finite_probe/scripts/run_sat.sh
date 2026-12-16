#!/bin/bash
# After run_main.sh: Vampire's satisfiability schedule on the plain problems (a saturation = a nontrivial model exists).
set -e
cd "$(dirname "$0")/../.."
.venv/bin/python src/finite_probe.py run vsat none 600 4 work/m53.tsv work/fin/m53.jsonl
echo sat done
