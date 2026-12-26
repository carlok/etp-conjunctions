#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""cyclotomic_check.py --input facts.tsv cyc_in.txt       write the input of the C++ scan
   cyclotomic_check.py out.jsonl scan1.txt [scan2.txt ...]   re-check every hit on its full multiplication table"""
import glob,json,itertools,sys
from lawlib import *
D={}
if sys.argv[1]=='--input':
    F=[tuple(map(int,l.split()[:3])) for l in open(sys.argv[2]) if l[:1].isdigit()]; L=sorted({x for f in F for x in f}); ix={n:i for i,n in enumerate(L)}
    open(sys.argv[3],'w').write(f'{len(L)}\n'+'\n'.join(f'{n} {law(n)}' for n in L)+f'\n{len(F)}\n'+'\n'.join(' '.join(str(ix[x]) for x in f) for f in F)+'\n'); sys.exit()
for f in sys.argv[2:]:
    for l in open(f):
        p=l.split()
        if len(p)==7 and p[3].startswith('q='): k=tuple(map(int,p[:3])); q=int(p[3][2:]); D.setdefault(k,(q,int(p[4][2:]),int(p[5][2:]),[int(x) for x in p[6][2:].split(',')])) if k not in D or D[k][0]<=q else D.__setitem__(k,(q,int(p[4][2:]),int(p[5][2:]),[int(x) for x in p[6][2:].split(',')]))
def table(q,e,g,c):
    cl={}; t=1
    for i in range(q-1): cl[t]=i%e; t=t*g%q
    return [[(x+(c[cl[(y-x)%q]]*(y-x) if x!=y else 0))%q for y in range(q)] for x in range(q)]
def ev(t,m,T): return m[t] if isinstance(t,str) else T[ev(t[0],m,T)][ev(t[1],m,T)]
def holds(n,T):
    l,r=parse(E[n]); vs=sorted({c for c in str(l)+str(r) if c in 'xyzwuv'}); return all(ev(l,dict(zip(vs,v)),T)==ev(r,dict(zip(vs,v)),T) for v in itertools.product(range(len(T)),repeat=len(vs)))
g=open(sys.argv[1],'w'); n=0
for k,(q,e,gg,c) in sorted(D.items()):
    T=table(q,e,gg,c); ok=(holds(k[0],T),holds(k[1],T),holds(k[2],T)); assert ok==(True,True,False),(k,ok); n+=1
    g.write(json.dumps(dict(a=k[0],b=k[1],c=k[2],q=q,e=e,g=gg,coef=c))+'\n')
print(n,'cyclotomic models confirmed on full tables:',[(k,v[0]) for k,v in sorted(D.items())])
