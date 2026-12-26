#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check results/translation_invariant_models.jsonl on full multiplication tables, with all variables free.

Model: the group Z_m x| Z_r with (a,b)(c,d) = (a + k^b c, b + d), element (a,b) numbered a + m*b, and
x*y = x.f(x^-1 y). Each line must satisfy laws a and b and violate law c (c = 2 means x = y)."""
import json
import os
import sys
import numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import lawlib as L
E=L.load()
def table(m,r,k,f):
    n=m*r; T=np.zeros((n,n),dtype=np.int64)
    el=[(a,b) for b in range(r) for a in range(m)]; ix={e:i for i,e in enumerate(el)}
    mul=lambda p,q:((p[0]+pow(k,p[1],m)*q[0])%m,(p[1]+q[1])%r)
    assert all(mul(mul(p,q),s)==mul(p,mul(q,s)) for p in el for q in el for s in el)
    inv={p:q for p in el for q in el if mul(p,q)==(0,0)}
    for x in el:
        for y in el: T[ix[x],ix[y]]=ix[mul(x,el[f[ix[mul(inv[x],y)]]])]
    return T
def holds(T,num):
    l,r=L.parse(E[num]); vs=sorted({c for c in E[num] if c.isalpha()}); n=len(T)
    g=np.meshgrid(*[np.arange(n)]*len(vs),indexing='ij'); env=dict(zip(vs,g))
    def ev(t): return env[t] if isinstance(t,str) else T[ev(t[0]),ev(t[1])]
    return bool(np.array_equal(ev(l),ev(r)))
if __name__=='__main__':
    p=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','results','translation_invariant_models.jsonl')
    ok=bad=0
    for line in open(p):
        d=json.loads(line); T=table(d['m'],d['r'],d['k'],d['f'])
        good=len(T)>1 and len(d['f'])==len(T) and holds(T,d['a']) and holds(T,d['b']) and not holds(T,d['c'])
        ok+=good; bad+=not good
        if not good: print('BAD',line.strip())
    print('verified',ok,'bad',bad); sys.exit(1 if bad else 0)
