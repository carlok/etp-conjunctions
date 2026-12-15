#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pilot theory of arXiv:2612.19017 (A.14): after duet's stage-a model census, attack every surviving law of
order <= 4 that holds in all corpus models of A1, A2, A3 and that no single axiom gives (corpus-wise).
E 10 s for a proof, then Mace4 2-7 for a countermodel; proved laws get their minimal cores (subsets of axioms).
Runs in the soup container: python3 /out/pilot2.py ; Corpus(None), nothing written to duet's data.
"""
import json, sys
from concurrent.futures import ThreadPoolExecutor
import numpy as np
sys.path.insert(0, '/app')
from soup.named import law_index
from soup.core import Corpus
from soup.verify import stage_a, CONFIGS, LAWS
from soup.provers import prove_e, mace4
from soup.offdiag import ONEVAR

AX = {'A1': '(x·x)·y = y∘(x·y)', 'A2': '(x·y)∘x = x·y', 'A3': '(x∘y)·y = x∘(y·y)'}
idx = {k: law_index(v) for k, v in AX.items()}; names = {v: k for k, v in idx.items()}
T = sorted(idx.values())
C = Corpus(None)
out = stage_a(C, T, CONFIGS['DEFAULTS'], tag=':pilot')
def imp(S):
    v = C.implied(list(S)); return np.zeros(len(LAWS), bool) if v is None else v
full = imp(T)
single = imp([T[0]]) | imp([T[1]]) | imp([T[2]])
cand = [int(e) for e in np.flatnonzero(full & ~single)]
print('corpus models of T:', C.stats(T)[0], 'implied:', int(full.sum()), 'candidates (no single axiom):', len(cand), flush=True)

subsets = [(a, b) for a in T for b in T if a < b] + [tuple(T)]
def attack(e):
    r = {'law': LAWS[e], 'idx': e, 'one_variable': bool(ONEVAR[e])}
    p = prove_e(T, e, cpu_limit=10)
    if p['status'] == 'proved':
        r['status'] = 'proved'; r['e_steps'] = p['proof_steps']
        cores = []
        for S in subsets:
            if any(set(c) <= set(S) for c in cores): continue
            if not imp(S)[e]: continue
            if prove_e(list(S), e, cpu_limit=10)['status'] == 'proved': cores.append(S)
        r['cores'] = [[names[s] for s in S] for S in cores]
        return r
    m = mace4(T, e, start=2, end=7, seconds=60)
    if m['size']:
        r['status'] = 'refuted'; r['size'] = m['size']
    else:
        r['status'] = 'open'; r['e'] = p['status']; r['mace4'] = m['reason']
    return r

with ThreadPoolExecutor(8) as ex:
    R = list(ex.map(attack, cand))
from collections import Counter
summ = dict(models=C.stats(T)[0], implied=int(full.sum()), candidates=len(cand),
            status=Counter(r['status'] for r in R),
            proved_two_variable=sum(r['status'] == 'proved' and not r['one_variable'] for r in R),
            cores=Counter(tuple(map(tuple, r.get('cores', []))) for r in R if r['status'] == 'proved'))
json.dump(dict(axioms=AX, summary={k: (dict((str(a), b) for a, b in v.items()) if isinstance(v, Counter) else v)
                                    for k, v in summ.items()}, laws=R),
          open('/out/pilot2_result.json', 'w'), indent=1)
print(summ)
for r in R:
    if r['status'] != 'refuted': print(r)
