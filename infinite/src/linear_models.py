#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Explicit finite models for the linear refutations: x*y = A x + B y on F_p^d, with A,B the action of a,b on the quotient algebra.
Each model is then checked directly (matrix identities, no Groebner basis involved)."""
import json,subprocess,os,sys,itertools
from lawlib import *
def rs(p): return ','.join(f'{c}*{w or "1"}' for w,c in p.items())
def rl(n): return relations(parse(E[n]))
def basis(a,b,p):
    o=subprocess.run([os.path.join(BUILD,'nc_groebner')],input=f'x {p} 1,1 0 40 400 5000 | '+' ; '.join(map(rs,rl(a)+rl(b)))+' |\n',capture_output=True,text=True,env=dict(os.environ,SHOW='1')).stdout
    h,t,g=o.split('|'); assert h.split()[1]=='FIN',o
    R={}
    for r in g.strip().split(';'):
        if not r.strip(): continue
        l,rhs=r.strip().split('->'); q={}
        if rhs!='0':
            for m in rhs.split('+'):
                i=0
                while i<len(m) and m[i].isdigit(): i+=1
                q[m[i:]]=(q.get(m[i:],0)+int(m[:i] or 1))%p
        R[l]=q
    return R
def reduce(f,R,p):
    out={}; f=dict(f)
    while f:
        w=max(f,key=lambda w:(len(w),w)); c=f.pop(w); hit=None
        for l in R:
            i=w.find(l)
            if i>=0: hit=(l,i);break
        if not hit: out[w]=(out.get(w,0)+c)%p; continue
        l,i=hit
        for t,k in R[l].items():
            x=w[:i]+t+w[i+len(l):]; f[x]=(f.get(x,0)+c*k)%p
            if not f[x]: del f[x]
    return {w:c for w,c in out.items() if c}
def mats(R,p):
    words=['']; i=0
    while i<len(words):
        for ch in 'ab':
            w=ch+words[i]
            if all(l not in w for l in R) and w not in words: words.append(w)
        i+=1
        if len(words)>200: return None
    ix={w:i for i,w in enumerate(words)}; d=len(words); M=[]
    for ch in 'ab':
        m=[[0]*d for _ in range(d)]
        for w in words:
            for t,c in reduce({ch+w:1},R,p).items(): m[ix[t]][ix[w]]=c
        M.append(m)
    return M
def mul(X,Y,p): return [[sum(x*y for x,y in zip(r,c))%p for c in zip(*Y)] for r in X]
def polyval(f,A,B,p):
    d=len(A); S=[[0]*d for _ in range(d)]
    for w,c in f.items():
        m=[[int(i==j) for j in range(d)] for i in range(d)]
        for ch in w: m=mul(m,A if ch=='a' else B,p)
        S=[[(s+c*x)%p for s,x in zip(r,q)] for r,q in zip(S,m)]
    return S
zero=lambda S:not any(map(any,S))
if __name__=='__main__':
    n=0; g=open(sys.argv[2],'w')
    for d in map(json.loads,open(sys.argv[1])):
        p,_=d['models'][0]; A,B=mats(basis(d['a'],d['b'],p),p)
        assert all(zero(polyval(f,A,B,p)) for k in(d['a'],d['b']) for f in rl(k)); assert any(not zero(polyval(f,A,B,p)) for f in rl(d['c']))
        n+=1; g.write(json.dumps(dict(set=d['set'],a=d['a'],b=d['b'],c=d['c'],p=p,dim=len(A),size=p**len(A),A=A,B=B))+'\n')
    print('models built and checked directly:',n)
