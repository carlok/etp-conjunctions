#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exhaustive case check of the extension lemma for a greedy certificate (I,N). Written independently of greedy_complete.cpp.

Claim checked: let R be ANY partial operation satisfying the Horn clauses I (and functional), a*b undefined in R, c not in R.
Then S = R + {instances of N} is functional, satisfies I, and defines a*b.
Every body instance in S splits each atom into 'old' or 'instance of entry e'; the most general such situation is a finite
set Q of old atoms.  The case is fine if chasing Q with I defines a*b (contradiction), or the head already holds in S."""
import sys,json,itertools,collections,time
from verify_sim import cert,chase,matches
from verify_fol import horn
from lawlib import *
FUN=([('x','y','z'),('x','y','w')],('z','w'))
class Case:
    __slots__=('p','old')
    def __init__(s,p,old): s.p=p; s.old=old
    def copy(s): return Case(dict(s.p),set(s.old))
    def f(s,x):
        while s.p.get(x,x)!=x: x=s.p[x]
        return x
    def join(s,x,y):
        x,y=s.f(x),s.f(y)
        if x==y: return True
        if y=='c': x,y=y,x
        if x=='c':
            if y in s.old: return False
            s.p[y]='c'; return True
        if y in('a','b') and x not in('a','b'): x,y=y,x
        s.p[y]=x
        if y in s.old: s.old.discard(y); s.old.add(x)
        return True
    def mark(s,x):
        x=s.f(x)
        if x=='c': return False
        s.old.add(x); return True
def check(I,N,maxcases=10**7):
    ncase=0; fails=[]; seen={}
    def old_facts(st,Q):
        """chase Q under I. returns (partial table, class map) or None if a*b gets defined"""
        names={}
        def nid(x):
            x=st.f(x)
            if x not in names: names[x]=len(names)
            return names[x]
        a,b=nid('a'),nid('b'); T={}; par=None; eqs=[]
        for v in sorted(st.old): nid(v)
        at=sorted({tuple(nid(x) for x in q) for q in Q})
        key=(a,b,len(names),tuple(at))
        if key not in seen:
            clauses=I+[FUN]; n=len(names); T={}; pend=[]
            I2=list(I)
            # load atoms; clashes are handled by adding equality clauses through a fresh pre-merge
            par=list(range(n))
            def g(x):
                while par[x]!=x:x=par[x]
                return x
            ch=True
            while ch:
                ch=False; T={}
                for (x,y,z) in at:
                    k=(g(x),g(y)); z=g(z)
                    if k in T and g(T[k])!=z: par[max(g(T[k]),z)]=min(g(T[k]),z); ch=True
                    T[k]=g(z)
            live=sorted({g(x) for x in range(n)}); ren={x:i for i,x in enumerate(live)}
            T1={(ren[x],ren[y]):ren[g(z)] for (x,y),z in T.items()}
            T2,f2=chase(T1,len(live),I2); m={x:f2(ren[g(x)]) for x in range(n)}
            seen[key]=(T2,m,(m[a],m[b]) in T2)
        T2,m,defd=seen[key]
        return None if defd else (T2,{x:m[i] for x,i in names.items()})
    def head_ok(st,Q,h):
        """h: names. True iff head holds in S for this situation"""
        r=old_facts(st,Q)
        if r is None: return True
        T,m=r; H=[st.f(x) for x in h]; val=[('c' if x=='c' else m[x]) for x in H]
        if len(h)==2: return val[0]==val[1]
        if 'c' not in val: 
            if T.get((val[0],val[1]))==val[2]: return True
        A,B=m[st.f('a')],m[st.f('b')]
        for eq,cfg,at in N:
            if eq and A!=B: continue
            mm={'a':A,'b':B,'c':'c'}; ok=True
            for x,v in zip(at,val):
                if x!='c' and v=='c' or mm.get(x,v)!=v: ok=False;break
                mm[x]=v
            if ok and any(True for _ in matches(list(cfg),T,None,mm)): return True
        return False
    def rec(cl,i,st,Q,used):
        nonlocal ncase
        body,h=cl
        if i==len(body):
            bv={x for A in body for x in A}; fr=[v for v in dict.fromkeys(h) if v not in bv]
            for ch in itertools.product('oc',repeat=len(fr)):
                s2=st.copy()
                if not all(s2.mark('_'+v) if k=='o' else s2.join('_'+v,'c') for v,k in zip(fr,ch)): continue
                if not used and 'c' not in ch: continue
                ncase+=1
                if ncase>maxcases: raise OverflowError
                if not head_ok(s2,Q,['_'+x for x in h]): fails.append((cl,[(s2.f(x),s2.f(y),s2.f(z)) for x,y,z in Q]))
            return
        A=['_'+x for x in body[i]]
        s2=st.copy()
        if all(s2.mark(x) for x in A): rec(cl,i+1,s2,Q+[tuple(A)],used)
        for j,(eq,cfg,at) in enumerate(N):
            s2=st.copy(); nm=lambda x:x if x in'abc' else f'{x}{i}'
            for x in {x for t in list(cfg)+[at] for x in t}-set('abc'): s2.old.add(nm(x))
            if eq and not s2.join('a','b'): continue
            if all(s2.join(x,nm(y)) for x,y in zip(A,at)): rec(cl,i+1,s2,Q+[tuple(nm(x) for x in t) for t in cfg],True)
    for cl in I+[FUN]: rec(cl,0,Case({},{'a','b'}),[],False)
    if not any(not eq and not cfg and tuple(at)==('a','b','c') for eq,cfg,at in N): fails.append('a*b not defined')
    return fails,ncase
def laws_ok(I,ns):
    for n in ns:
        for B,h in horn(parse(E[n])):
            vs=list(dict.fromkeys([x for A in B for x in A]+list(h))); ix={v:i for i,v in enumerate(vs)}
            T,f=chase({(ix[x],ix[y]):ix[z] for x,y,z in B},len(vs),I)
            if T.get((f(ix[h[0]]),f(ix[h[1]])))!=f(ix[h[2]]): return False
    return True
if __name__=='__main__':
    src,dst=sys.argv[1:3]; lim=float(sys.argv[3]) if len(sys.argv)>3 else 1e9; t0=time.time()
    open(dst,'a').close(); done={tuple(json.loads(l)[:3]) for l in open(dst)}; c=collections.Counter(); memo={}; tot=0
    out=open(dst,'a')
    for l in open(src):
        d=json.loads(l); k=(d['a'],d['b'],d['c'])
        if d['status']!='MODEL' or k in done: continue
        if time.time()-t0>lim: c['not reached']+=1; continue
        I,N=cert(d['line']); mk=(k[:2],str(I),str(N),str(d.get('extra')))
        if mk not in memo:
            try:
                bad,nc=check(I,N); ok=not bad and laws_ok(I,k[:2]+tuple(int(x) for x in d.get('extra') or () if str(x).isdigit())); memo[mk]=(ok,nc)
                if not ok: print('FAIL',k,bad[:2],flush=True)
            except OverflowError: memo[mk]=(None,0)
        ok,nc=memo[mk]; c[str(ok)]+=1; tot+=nc; out.write(json.dumps([*k,ok,nc])+'\n'); out.flush()
    print(dict(c),'cases',tot,'distinct',len(memo),round(time.time()-t0),'s')
