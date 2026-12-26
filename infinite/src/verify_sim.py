#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent verification of greedy certificates (I,N).
 A. seed: chase of the goal's subterms under I keeps lhs != rhs; laws follow from I
 B. simulation: grow the seed by random products, forced entries read from N, re-checking every law instance directly
 C. (verify_ext.py: exhaustive; verify_fol.py) the extension lemma as first-order problems for E/Vampire"""
import sys,json,random,re,itertools
from lawlib import *
def cert(line):
    m=line[line.index(' ms='):]; m=m[m.index(' ',1):] if ' ' in m[1:] else ''
    Is,Ns=m.split('#'); I=[];N=[]
    for s in re.findall(r'\[([^\]]*)\]',Is):
        b,h=s.split('>'); body=[tuple(x) for x in b.split(',') if x]; I.append((body,tuple(h.split('=')) if '=' in h else tuple(h)))
    for s in re.findall(r'\(([^)]*)\)',Ns):
        eq=s.startswith('=:'); s=s[2:] if eq else s; b,h=s.split('>'); N.append((eq,[tuple(x) for x in b.split(',') if x],tuple(h)))
    return I,N
def matches(body,T,by,m0):
    if not body: yield m0; return
    (u,v,w),rest=body[0],body[1:]
    if u in m0 and v in m0:
        z=T.get((m0[u],m0[v]))
        if z is not None and m0.get(w,z)==z: yield from matches(rest,T,by,{**m0,w:z})
        return
    for (x,y),z in list(T.items()):
        if m0.get(u,x)!=x or m0.get(v,y)!=y or (u==v and x!=y): continue
        m={**m0,u:x,v:y}
        if m.get(w,z)!=z: continue
        m[w]=z; yield from matches(rest,T,by,m)
def chase(T,n,I):
    """T dict, elements 0..n-1; returns parent map; merges allowed"""
    par=list(range(n))
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    def norm():
        nonlocal T
        ch=True
        while ch:
            ch=False; S={}
            for (x,y),z in T.items():
                k=(f(x),f(y)); z=f(z)
                if k in S and S[k]!=z: par[max(S[k],z)]=min(S[k],z); ch=True
                S[k]=f(z)
            T=S
    ch=True
    while ch:
        ch=False
        for body,h in I:
            again=True
            while again:
                again=False
                els=[x for x in range(n) if f(x)==x]
                for m in matches(body,T,None,{}):
                    fr=[v for v in dict.fromkeys(h) if v not in m]
                    for vals in itertools.product(els,repeat=len(fr)):
                        mm={**m,**dict(zip(fr,vals))}
                        if len(h)==2:
                            if mm[h[0]]!=mm[h[1]]: par[max(mm[h[0]],mm[h[1]])]=min(mm[h[0]],mm[h[1]]); norm(); again=ch=True; break
                        else:
                            k=(mm[h[0]],mm[h[1]]); z=T.get(k)
                            if z is None: T[k]=mm[h[2]]; again=ch=True; break
                            if z!=mm[h[2]]: par[max(z,mm[h[2]])]=min(z,mm[h[2]]); norm(); again=ch=True; break
                    if again: break
    return T,f
def flat(t,T,vm,cnt):
    if isinstance(t,str):
        if t not in vm: vm[t]=cnt[0]; cnt[0]+=1
        return vm[t]
    x=flat(t[0],T,vm,cnt); y=flat(t[1],T,vm,cnt)
    if (x,y) not in T: T[x,y]=cnt[0]; cnt[0]+=1
    return T[x,y]
def evalp(t,m,T):
    if isinstance(t,str): return m[t]
    x=evalp(t[0],m,T); y=evalp(t[1],m,T)
    return None if x is None or y is None else T.get((x,y))
def tvars(t): return [t] if isinstance(t,str) else tvars(t[0])+tvars(t[1])
def sub_ok(law,T,n,focus=None):
    """every assignment: both sides defined => equal; one side defined and the other's root children defined => root defined"""
    l,r=law; vs=list(dict.fromkeys(tvars(l)+tvars(r)))
    for vals in itertools.product(range(n),repeat=len(vs)):
        m=dict(zip(vs,vals)); a=evalp(l,m,T); b=evalp(r,m,T)
        if a is not None and b is not None and a!=b: return False,(m,a,b)
        for s,o in((l,b),(r,a)):
            if o is not None and not isinstance(s,str):
                x=evalp(s[0],m,T); y=evalp(s[1],m,T)
                if x is not None and y is not None and T.get((x,y))!=o: return False,(m,'forced',s)
    return True,None
def verify(a,b,c,line,seeds=2,steps=9,extra=()):
    I,N=cert(line); L=[parse(E[n]) for n in (a,b)+tuple(extra)]; G=parse(E[c])
    T={}; vm={}; cnt=[0]; l=flat(G[0],T,vm,cnt); r=flat(G[1],T,vm,cnt); n=cnt[0]
    T,f=chase(T,n,I)
    if f(l)==f(r): return 'seed collapses'
    els=sorted({f(x) for x in range(n)}); ren={x:i for i,x in enumerate(els)}
    T0={(ren[f(x)],ren[f(y)]):ren[f(z)] for (x,y),z in T.items()}; n0=len(els); gl,gr=ren[f(l)],ren[f(r)]
    for s in range(seeds):
        rnd=random.Random(s); T=dict(T0); n=n0
        for law in L:
            ok,w=sub_ok(law,T,n)
            if not ok: return f'seed violates law: {w}'
        for st in range(steps):
            und=[(x,y) for x in range(n) for y in range(n) if (x,y) not in T]
            if not und: break
            low=[p for p in und if max(p)<=min(max(q) for q in und)+1]
            A,B=rnd.choice(low if st%2 else und); C=n; new={}
            for eq,cfg,at in N:
                if eq and A!=B: continue
                for m in matches([tuple(x) for x in cfg],T,None,{'a':A,'b':B}):
                    m={**m,'c':C}
                    if m['a']!=A or m['b']!=B: continue
                    fr=[v for v in dict.fromkeys(at) if v not in m]
                    for vals in itertools.product(range(n),repeat=len(fr)):
                        mm={**m,**dict(zip(fr,vals))}; k=(mm[at[0]],mm[at[1]]); z=mm[at[2]]
                        if T.get(k,z)!=z or new.get(k,z)!=z: return f'entry conflict {k}'
                        new[k]=z
            if new.get((A,B))!=C: return 'product not defined'
            T.update(new); n+=1
            for law in L:
                if n**len(set(tvars(law[0])+tvars(law[1])))>60000: continue
                ok,w=sub_ok(law,T,n)
                if not ok: return f'law violated after {st+1} steps: {w}'
        if evalp(G[0],{v:ren[f(i)] for v,i in vm.items()},T)==evalp(G[1],{v:ren[f(i)] for v,i in vm.items()},T): return 'goal holds'
    return 'ok'
if __name__=='__main__':
    import collections; c=collections.Counter()
    for l in open(sys.argv[1]):
        d=json.loads(l)
        if d['status']!='MODEL': continue
        try: v=verify(d['a'],d['b'],d['c'],d['line'],extra=tuple(int(x) for x in d.get('extra') or () if str(x).isdigit()))
        except Exception as e: v='EXC '+repr(e)[:80]
        c[v.split(':')[0]]+=1
        if v!='ok' and c[v.split(':')[0]]<4: print(d['a'],d['b'],d['c'],v)
    print(dict(c))
