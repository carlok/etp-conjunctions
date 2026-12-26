#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Test every fact at exactly the candidate primes found by linear_primes.py. Together with the characteristic-zero
verdict this decides whether a linear model exists over any field.
usage: linear_candidates.py out.jsonl primes1.jsonl [primes2.jsonl ...]"""
import json,subprocess,collections,sys
from lawlib import *
L={}
def rl(n):
    if n not in L: L[n]=relations(parse(E[n]))
    return L[n]
def rs(p): return ','.join(f'{c}*{w or "1"}' for w,c in p.items())
tot=collections.Counter(); summ=open(sys.argv[1],'w')
for path in sys.argv[2:]:
    s=os.path.basename(path).split('.')[0]; F=[json.loads(l) for l in open(path)]
    jobs=[f"{f['a']},{f['b']},{f['c']},{p} {p} {w} {sw} 40 400 5000 | "+' ; '.join(map(rs,rl(f['a'])+rl(f['b'])))+' | '+' ; '.join(map(rs,rl(f['c']))) for f in F for p in f['primes'] if p<2**30 for w,sw in (('1,1',0),('1,1',1))]
    out=subprocess.run([os.path.join(BUILD,'nc_groebner')],input='\n'.join(jobs)+'\n',capture_output=True,text=True).stdout
    st=collections.defaultdict(dict)
    for l in out.splitlines():
        h,t,_=l.split('|'); k,v,ng,md,dim=h.split(); a,b,c,p=map(int,k.split(',')); st[(a,b,c)].setdefault(p,[]).append((v,''.join(t.split()),dim))
    huge=[(f['a'],f['b'],f['c'],p) for f in F for p in f['primes'] if p>=2**30]
    for f in F:
        k=(f['a'],f['b'],f['c']); good=[]; und=f['char0']=='LIM'
        for p,v in st[k].items():
            assert len({(x[0],'N' in x[1]) for x in v if x[0]!='LIM'})<=1,(k,p,v)
            fin=[x for x in v if x[0]=='FIN' and 'N' in x[1]]
            if fin: good.append((p,fin[0][2]))
            if all(x[0]=='LIM' for x in v): und=True
        r='REFUTED' if good or f['char0']=='REF0' else 'UNDECIDED' if und else 'NOLIN'; tot[(s,r)]+=1
        if r=='REFUTED': summ.write(json.dumps(dict(set=s,a=k[0],b=k[1],c=k[2],models=good))+'\n')
    print(s,'facts',len(F),'candidate primes tested',sum(len(f['primes']) for f in F),'>=2^30:',huge[:5],len(huge))
print(dict(tot))
