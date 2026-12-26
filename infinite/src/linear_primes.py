#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Non-commutative Buchberger over Q with integer (primitive) polynomials, recording every prime that divides a
leading coefficient used as a pivot.  For a prime p outside that set the same run is valid over F_p, so
1 in I over Q  =>  1 in I over F_p, and a target reducing to 0 over Q reduces to 0 over F_p."""
import sys,json,heapq
from math import gcd
from functools import reduce as fold
from lawlib import *
from sympy import factorint
ORD=[(1,1,0),(1,1,1),(1,2,0),(2,1,0),(1,2,1),(2,1,1),(1,3,0),(3,1,0)]
CUR=ORD[0]
TR=str.maketrans('ab','ba')
def key(w):
    wa,wb,sw=CUR; n=w.count('a')
    return (wa*n+wb*(len(w)-n),len(w),w.translate(TR) if sw else w)
def prim(f):
    g=0
    for c in f.values(): g=gcd(g,c)
    if g>1: f={w:c//g for w,c in f.items()}
    return f,g
class Lim(Exception): pass
def run(rels,targets=(),maxdeg=24,maxn=200,maxsteps=20000):
    piv=set(); G=[]; steps=0
    def red(f):
        nonlocal steps
        out={}; f=dict(f); mult=1
        while f:
            steps+=1
            if steps>maxsteps: raise Lim
            w=max(f,key=key); c=f[w]; hit=None
            for g in G:
                if g is None: continue
                i=w.find(g[0])
                if i>=0: hit=(g,i); break
            if hit is None: out[w]=c; del f[w]; continue
            (lm,lc,tail),i=hit; l,r=w[:i],w[i+len(lm):]
            # multiply f,out by lc/gcd, subtract
            d=gcd(lc,c); m=lc//d; k=c//d
            if m!=1:
                f={x:y*m for x,y in f.items()}; out={x:y*m for x,y in out.items()}
            del f[w]
            for t,tc in tail.items():
                x=l+t+r; v=f.get(x,0)-k*tc
                if v: f[x]=v
                else: f.pop(x,None)
        return out
    todo=[dict(r) for r in rels]; q=[]; n=0
    def insert(f):
        nonlocal n
        f,g=prim(f); 
        if g>1: piv.add(g)      # content divided out: p | g may lose the relation
        lm=max(f,key=key); lc=f[lm]
        if lc<0: f={w:-c for w,c in f.items()}; lc=-lc
        if lc>1: piv.add(lc)
        if lm=='': return True
        for i,h in enumerate(G):
            if h is not None and lm in h[0]:
                x={h[0]:h[1]}; x.update(h[2]); todo.append(x); G[i]=None
        G.append((lm,lc,{w:c for w,c in f.items() if w!=lm})); j=len(G)-1
        for i,h in enumerate(G):
            if h is None: continue
            u=h[0]
            for k in range(1,min(len(u),len(lm))):
                if u[-k:]==lm[:k]: heapq.heappush(q,(len(u)+len(lm)-k,n,i,j,k)); n+=1
                if i!=j and lm[-k:]==u[:k]: heapq.heappush(q,(len(u)+len(lm)-k,n,j,i,k)); n+=1
        return False
    try:
        while True:
            if todo:
                todo.sort(key=lambda f:key(max(f,key=key)) if f else (-1,0,''))
                f=todo.pop(0)
                if not f: continue
                f=red(f)
                if f and insert(f): return 'ONE',piv,[]
                continue
            if not q: st='FIN'; break
            deg,_,i,j,k=heapq.heappop(q)
            if G[i] is None or G[j] is None: continue
            if deg>maxdeg or sum(g is not None for g in G)>maxn: st='LIM'; break
            (u,uc,ut),(v,vc,vt)=G[i],G[j]; d=gcd(uc,vc); f={}
            for t,c in ut.items(): x=t+v[k:]; f[x]=f.get(x,0)+c*(vc//d)
            for t,c in vt.items():
                x=u[:len(u)-k]+t; f[x]=f.get(x,0)-c*(uc//d)
            f={x:c for x,c in f.items() if c}
            f=red(f)
            if f and insert(f): return 'ONE',piv,[]
        return st,piv,[bool(red(t)) for t in targets]
    except Lim: return 'LIM',piv,None

from gmpy2 import mpz
import gmpy2
def radical_gcd(m,piv):
    """part of m supported on primes dividing prod(piv); m=None means no information yet"""
    P=mpz(1)
    for x in piv: P*=x
    if m is None: return P
    out=mpz(1)
    while True:                      # collect gcd parts
        g=gmpy2.gcd(m,P)
        if g==1: return out
        out*=g; m//=g
def decide(rels,targets,norders=8,need=2):
    """returns (char0 verdict, candidate primes, leftover composite)"""
    global CUR
    m=None; st0=None; good=0
    for o in ORD[:norders]:
        CUR=o
        st,piv,t=run(rels,targets)
        if st=='LIM': continue
        v='REF0' if st=='FIN' and any(t) else 'ONE' if st=='ONE' else 'ZERO'
        assert st0 in (None,v),(st0,v); st0=v; m=radical_gcd(m,piv); good+=1
        if good>=need and m<10**12: break
    CUR=ORD[0]
    if st0 is None: return 'LIM',[],1
    f=factorint(int(m),limit=2*10**6,use_rho=True,use_pm1=False,use_ecm=False) if m>1 else {}
    ps=[int(p) for p in f if gmpy2.is_prime(mpz(int(p)))]; left=1
    for p in f:
        if not gmpy2.is_prime(mpz(int(p))): left*=int(p)
    return st0,sorted(ps),left
if __name__=='__main__':
    from collections import Counter; c=Counter(); 
    g=open(sys.argv[2],'w'); P={}
    def rl(n):
        if n not in P: P[n]=relations(parse(E[n]))
        return P[n]
    for l in open(sys.argv[1]):
        A,B,C=map(int,l.split()[:3])
        v,ps,left=decide(rl(A)+rl(B),rl(C))
        c[v]+=1; c['leftover']+=left>1; g.write(json.dumps(dict(a=A,b=B,c=C,char0=v,primes=ps,left=str(left)))+'\n'); g.flush()
    print(sys.argv[1],dict(c))
