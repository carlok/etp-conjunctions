#!/bin/bash
set -e
cd "$(dirname "$0")/../.."
PY=.venv/bin/python
$PY src/finite_probe.py run vampire full 60 10 work/fin/neg40.tsv work/fin/controls.jsonl
$PY src/finite_probe.py run vampire LRS  60 10 work/fin/neg40.tsv work/fin/controls.jsonl
$PY src/finite_probe.py run vampire LRS  60 10 work/fin/austin40.tsv work/fin/controls.jsonl
$PY src/finite_probe.py run vampire none 60 10 work/fin/austin40.tsv work/fin/controls.jsonl
echo controls done
