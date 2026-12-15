#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run the two-operation pilot theory of arXiv:2612.19017 (appendix A.14) through duet's checks.
⋆ is written ·, ◇ is written ∘. Runs inside the soup container: python3 /out/pilot.py
Corpus(None): nothing is written to duet's data.
"""
import json, sys, time
import numpy as np
sys.path.insert(0, '/app')
from soup.named import law_index
from soup.core import Corpus
from soup.verify import stage_a, stage_b, CONFIGS, LAWS
from soup.taxonomy import family_of
from soup.cores import minimal_cores

AX = {'A1': '(x·x)·y = y∘(x·y)', 'A2': '(x·y)∘x = x·y', 'A3': '(x∘y)·y = x∘(y·y)'}
idx = {k: law_index(v) for k, v in AX.items()}
print('law indices', idx, flush=True)
T = sorted(idx.values())
C = Corpus(None)
rep = {'axioms': AX, 'indices': idx}

imp_T = C.implied(T)
rep['probe_models'] = C.stats(T)[0]
single = np.zeros_like(imp_T)
for t in T:
    s = C.implied([t])
    if s is not None: single |= s
pairs = {}
for a in T:
    for b in T:
        if a < b:
            p = C.implied([a, b])
            pairs[(a, b)] = p
needs_all = imp_T.copy()
for p in pairs.values():
    if p is not None: needs_all &= ~p
syn = imp_T & ~single
rep['level0'] = dict(implied=int(imp_T.sum()), not_by_single_law=int(syn.sum()), needs_all_three=int(needs_all.sum()))
rep['level0_needs_all_three'] = [LAWS[i] for i in np.flatnonzero(needs_all)][:40]
for (a, b), p in pairs.items():
    if p is None: continue
    e = p & ~(C.implied([a]) if C.implied([a]) is not None else 0) & ~(C.implied([b]) if C.implied([b]) is not None else 0)
    rep.setdefault('pair_level0', {})[f'{a}+{b}'] = int(e.sum())
rep['family'] = family_of(imp_T)
print('level0', rep['level0'], rep['family'], flush=True)

import os; CFGN = os.environ.get('CFG', 'V8'); cfg = CONFIGS[CFGN]; t0 = time.time(); rep['cfg'] = CFGN
out = stage_a(C, T, cfg, tag=':pilot')
out = stage_b(C, out, cfg)
rep['verify_secs'] = round(time.time() - t0, 1)
rep['verify'] = {k: out.get(k) for k in ('model_sizes', 'model_counts', 'redundant', 'independence_unconfirmed',
                                          'n_proved', 'n_refuted', 'open', 'gain', 'score', 'status', 'screen')}
rep['claims'] = [{k: c.get(k) for k in ('law', 'idx', 'order', 'status', 'difficulty', 'e_status', 'e_steps')}
                 for c in out.get('claims', [])]
print('verify', rep['verify'], flush=True)

cache = {}
rep['cores'] = []
for c in out.get('claims', []):
    if c.get('status') == 'proved' and c.get('idx') is not None:
        found, unknown, calls, certain = minimal_cores(T, c['idx'], C, cache)
        names = {v: k for k, v in idx.items()}
        rep['cores'].append(dict(law=c['law'], cores=[[names[s] for s in S] for S in found],
                                 unknown=[[names[s] for s in S] for S in unknown], certain=certain))
json.dump(rep, open(f'/out/pilot_result_{CFGN}.json', 'w'), indent=1, default=str)
print(json.dumps(rep, indent=1, default=str)[:6000])
