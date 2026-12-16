#!/bin/bash
# Option 2 on the 53 Mace4-exhausted collapse facts (work/m53.tsv). Local, 10 jobs.
set -e
cd "$(dirname "$0")/../.."
PY=.venv/bin/python
$PY src/finite_probe.py run vampire LRS  300 10 work/m53.tsv work/fin/m53.jsonl
$PY src/finite_probe.py run vampire full 300 10 work/m53.tsv work/fin/m53.jsonl
$PY src/finite_probe.py run esched  LRS  300 10 work/m53.tsv work/fin/m53.jsonl
echo finite phase done
$PY src/finite_probe.py run vampire none 1800 10 work/m53.tsv work/fin/m53.jsonl
echo main done
