#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run the greedy engine on a list of facts "A B C" and store every MODEL / PROVED verdict with its certificate.

  solve.py facts.tsv out.jsonl [--cfg "100 9 120 1500"] [--extra 40] [--extra '!abb>a=b'] [--wid 2] [--jobs 2]

--extra adds a third law (number) or a Horn rule to the search; the certificate still only has to satisfy A and B.
--wid N widens growing families of forced entries once a configuration has N atoms: --img 0 uses an inductive predicate
(no Lean certificate), --img 1 or 2 a definable superset (see greedy_complete.cpp; PROVED is dropped then).
MODEL lines read: id MODEL ... [invariants I] # (forced entries N) % {rules of the inductive families}.
PROVED is a by-product (a derivation of C valid in every magma); it carries no proof object, so confirm it with a prover."""
import argparse,collections,json
from lawlib import *
ap=argparse.ArgumentParser(); ap.add_argument('facts'); ap.add_argument('out'); ap.add_argument('--cfg',default='100 9 120 1500')
ap.add_argument('--extra',action='append',default=[]); ap.add_argument('--wid',default='99'); ap.add_argument('--img',default='0'); ap.add_argument('--jobs',type=int,default=2)
a=ap.parse_args()
F=[tuple(map(int,l.split()[:3])) for l in open(a.facts) if l[:1].isdigit()]; F=list(dict.fromkeys(F))
X=[law(int(x)) if x.isdigit() else x for x in a.extra]
r=run([(f'{x}&{y}&{z}',[law(x),law(y)]+X,law(z)) for x,y,z in F],a.cfg,env={'WID':a.wid,'IMG':a.img},P=a.jobs); c=collections.Counter()
with open(a.out,'w') as g:
    for x,y,z in F:
        v=r.get(f'{x}&{y}&{z}',('crash','')); c[v[0]]+=1
        if v[0]=='MODEL' or (v[0]=='PROVED' and not X and a.img=='0'):
            g.write(json.dumps(dict(a=x,b=y,c=z,status=v[0],extra=a.extra,line=v[1]))+'\n')
print(len(F),dict(c))
