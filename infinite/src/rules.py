#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""All Horn rules with at most two body atoms, up to renaming, with an equation or one of a few atom heads."""
import itertools
def canon(b,h):
    best=None
    for p in itertools.permutations(b):
        m={}; f=lambda x:m.setdefault(x,'abcdefgh'[len(m)]); bb=[''.join(f(x) for x in t) for t in p]; hh=''.join(f(x) if x!='=' else '=' for x in h)
        if '=' in hh: hh='='.join(sorted(hh.split('=')))
        k=(','.join(bb),hh)
        if best is None or k<best: best=k
    return best
def pats(n,start):
    # all atoms over variables already used plus new ones in order
    out=[]
    def rec(t,used):
        if len(t)==3: out.append(''.join(t)); return
        for i in range(used+1): rec(t+['abcdefgh'[i]],max(used,i+1))
    rec([],start); return out
R=set()
for a1 in pats(3,0):
    vs=sorted(set(a1))
    for x,y in itertools.combinations(vs,2): R.add(canon([a1],f'{x}={y}'))
    for h in itertools.product(vs,repeat=3):
        h=''.join(h)
        if h!=a1: R.add(canon([a1],h))
for a1 in pats(3,0):
    u=len(set(a1))
    for a2 in pats(3,u):
        if not set(a2)&set(a1) or a1==a2: continue
        for x,y in itertools.combinations(sorted(set(a1+a2)),2): R.add(canon([a1,a2],f'{x}={y}'))
RULES=['!'+b+'>'+h for b,h in sorted(R,key=lambda t:(len(t[0]),t))]
if __name__=='__main__': print(len(RULES),RULES[:30],RULES[-5:])
