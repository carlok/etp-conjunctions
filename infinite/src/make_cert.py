#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Turn a greedy certificate (I,N) for A & B |/= C into a Lean certificate for Check.check.
Mirrors the case order of Check.lean exactly; the search for chase steps is untrusted."""
import sys,json,itertools
from verify_sim import cert,chase,flat
from lawlib import *
VX={v:i for i,v in enumerate('xyzwuv')}
class Fail(Exception): pass
def look(s,x):
    for k,v in s:
        if k==x: return v
    return x
class St:
    __slots__=('s','F','O')
    def __init__(t,s,F,O): t.s,t.F,t.O=s,F,O
    def r(t,x): return look(t.s,x)
    def merge(t,x,y):
        x1,y1=t.r(x),t.r(y)
        if x1==y1: return t
        return St([(y1,x1)]+[(k,x1 if v==y1 else v) for k,v in t.s],t.F,t.O)
    def bad(t):
        c,a,b=t.r(2),t.r(0),t.r(1)
        return any(t.r(o)==c for o in t.O) or any((t.r(f[0])==a and t.r(f[1])==b) or c in(t.r(f[0]),t.r(f[1]),t.r(f[2])) for f in t.F)
    def rf(t): return {tuple(t.r(x) for x in f) for f in t.F}
    def has(t,u): return tuple(t.r(x) for x in u) in t.rf()
    def olds(t): return {t.r(o) for o in t.O}|{t.r(x) for f in t.F for x in f}
    def old(t,x): return t.r(x) in t.olds()
def nd(i,v): return v if v<3 else 64*(i+1)+v
def ge(i,env,v):
    for k,x in env:
        if k==v: return x
    return nd(i,v)
def optE(st,t,i,e):
    dg,cfg,hd=e; env=[]
    for v,x in zip(hd,t):
        if v<3 or any(k==v for k,_ in env): st=st.merge(x,ge(i,env,v))
        else: env=[(v,x)]+env
    s=st.merge(0,1) if dg else st
    O=s.O
    for k in (2,1,0):
        if hd[k]!=2: O=[s.r(ge(i,env,hd[k]))]+O
    return St(s.s,[tuple(s.r(ge(i,env,v)) for v in w) for w in cfg]+s.F,O)
def tag(st,x): return 2 if st.r(x)==st.r(2) else 1 if st.old(x) else 0
def cmp(g,v): return g!=1 if v==2 else g!=2
def opts(N,i,t,st):
    g=[tag(st,x) for x in t]
    return [s for s in [St(st.s,[tuple(st.r(x) for x in t)]+st.F,st.O)]+[optE(st,t,i,e) for e in N if all(cmp(a,v) for a,v in zip(g,e[2]))] if not s.bad()]
def hv(c): return list(c[2][:2]) if c[1] else list(c[2])
def free(c): return [v for v in hv(c) if not any(v in t for t in c[0])]
def spl(vs,st):
    if not vs: return [st]
    return spl(vs[1:],St(st.s,st.F,[3+vs[0]]+st.O))+spl(vs[1:],st.merge(3+vs[0],2))
def step(I,st,q):
    b,eq,h=I[q[0]]; f=lambda v:q[1][v] if v<len(q[1]) else 0
    rf=st.rf()
    if not all(tuple(st.r(f(x)) for x in t) in rf for t in b): return None
    ol=st.olds()
    if not all(st.r(f(v)) in ol for v in hv(I[q[0]])): return None
    return st.merge(f(h[0]),f(h[1])) if eq else St(st.s,[tuple(f(x) for x in h)]+st.F,st.O)
def match(b,facts,m):
    if not b: yield m; return
    t=b[0]
    for f in facts:
        m2=dict(m); ok=True
        for x,p in zip(t,f):
            if m2.setdefault(x,p)!=p: ok=False;break
        if ok: yield from match(b[1:],facts,m2)
def via(N,st,t):
    T=[st.r(x) for x in t]; ol=st.olds(); fs=sorted(st.rf())
    for k,(dg,cfg,hd) in enumerate(N):
        if dg and st.r(0)!=st.r(1): continue
        m={0:st.r(0),1:st.r(1),2:st.r(2)}; ok=True
        for x,p in zip(hd,T):
            if m.setdefault(x,p)!=p: ok=False;break
        if not ok: continue
        for m2 in match(cfg,fs,m):
            if all(v==2 or m2[v] in ol for v in hd): 
                mx=max([2]+[v for u in cfg+[hd] for v in u]); return k+1,[m2.get(v,0) for v in range(3,mx+1)]
    return None
def done(N,st,eq,t):
    if st.bad(): return (0,[])
    if eq: return (0,[]) if st.r(t[0])==st.r(t[1]) else None
    if st.has(t): return (0,[])
    return via(N,st,t)
def leaf(I,N,eq,t,st,lawmode=False):
    chk=(lambda s:(0,[]) if s.r(t[0])==s.r(t[1]) else None) if lawmode else (lambda s:done(N,s,eq,t))
    e=chk(st)
    if e is not None: return [],e
    tr=[]; cur=st
    for rnd in range(30):
        ch=False
        for j,(b,q,h) in enumerate(I):
            again=True
            while again:
                again=False; fs=sorted(cur.rf()); ol=sorted(cur.olds())
                for m in match(b,fs,{}):
                    fr=[v for v in dict.fromkeys(hv(I[j])) if v not in m]
                    for vals in itertools.product(ol,repeat=len(fr)):
                        mm={**m,**dict(zip(fr,vals))}
                        if q: new=mm[h[0]]!=mm[h[1]]
                        else: new=tuple(mm[x] for x in h) not in fs
                        if new:
                            nv=1+max([v for u in b for v in u]+list(hv(I[j]))); s=(j,[mm.get(v,0) for v in range(nv)])
                            cur=step(I,cur,s); assert cur is not None; tr.append(s); ch=again=True; break
                    if again: break
                if again:
                    e=chk(cur)
                    if e is not None: break
            if e is not None: break
        if e is not None or not ch: break
    if e is None: raise Fail('open case')
    # prune
    def run(tr):
        c=st
        for s in tr:
            c=step(I,c,s)
            if c is None: return None
        return chk(c)
    k=len(tr)-1
    while k>=0:
        t2=tr[:k]+tr[k+1:]; r=run(t2)
        if r is not None: tr,e=t2,r
        k-=1
    return tr,e
def term(t): return f'.v {VX[t]}' if isinstance(t,str) else f'.m ({term(t[0])}) ({term(t[1])})'
def lawc(I,law):
    D=[]; memo={}; vs=list(dict.fromkeys(v for v in 'xyzwuv' if v in str(law).replace("'",''))); b=1+max(VX[v] for v in vs); nx=[b]
    def go(t):
        if isinstance(t,str): return VX[t]
        k=(go(t[0]),go(t[1]))
        if k not in memo: memo[k]=nx[0]; nx[0]+=1; D.append(k+(memo[k],))
        return memo[k]
    p,q=go(law[0]),go(law[1]); tr,_=leaf(I,[],True,(p,q),St([],[tuple(x) for x in D],[]),True)
    return b,D,tr
def make(a,b,c,line,extra=None):
    I0,N0=cert(line); o=lambda x:ord(x)-97
    I=[([(0,1,2),(0,1,3)],True,(2,3,0))]
    for B,h in I0:
        B=[tuple(map(o,t)) for t in B]; I.append((B,len(h)==2,(o(h[0]),o(h[1]),0 if len(h)==2 else o(h[2]))))
    N=[(q,[tuple(map(o,t)) for t in cf],tuple(map(o,at))) for q,cf,at in N0]
    N.sort(key=lambda e:not(not e[0] and not e[1] and e[2]==(0,1,2)))
    H=[]
    def rec(cl,us,i,st):
        if not us: tr,(e,g)=leaf(I,N,cl[1],tuple(3+v for v in cl[2]),st); H.append((tr,e,g)); return
        for s in opts(N,i,us[0],st): rec(cl,us[1:],i+1,s)
    for cl in I:
        for s in [s for s in spl(free(cl),St([],[],[0,1])) if not s.bad()]: rec(cl,[tuple(3+v for v in t) for t in cl[0]],0,s)
    G=parse(E[c]); T={}; vm={}; cnt=[0]; l=flat(G[0],T,vm,cnt); r=flat(G[1],T,vm,cnt); T,f=chase(T,cnt[0],I0)
    if f(l)==f(r): raise Fail('goal holds in seed')
    els=sorted({f(x) for x in range(cnt[0])}); ren={x:i for i,x in enumerate(els)}
    Tb=sorted({(ren[f(x)],ren[f(y)],ren[f(z)]) for (x,y),z in T.items()}); mx=max(VX[v] for v in vm)
    inv={VX[v]:ren[f(i)] for v,i in vm.items()}; gv=[inv.get(k,0) for k in range(mx+1)]
    return dict(I=I,N=N,H=H,m=len(els),Tb=Tb,la=lawc(I,parse(E[a])),lb=lawc(I,parse(E[b])),gv=gv)
def L(x):
    if isinstance(x,bool): return 'true' if x else 'false'
    if isinstance(x,int): return str(x)
    if isinstance(x,tuple): return '('+','.join(map(L,x))+')'
    return '['+','.join(map(L,x))+']'
def lean(c):
    cl='['+','.join(f'.mk {L(b)} {L(q)} {L(h)}' for b,q,h in c['I'])+']'
    en='['+','.join(f'.mk {L(q)} {L(b)} {L(h)}' for q,b,h in c['N'])+']'
    hs='['+','.join(f'.mk {L([tuple(s) for s in tr])} {e} {L(g)}' for tr,e,g in c['H'])+']'
    lc=lambda t:f'(.mk {t[0]} {L(t[1])} {L([tuple(s) for s in t[2]])})'
    return f'.mk {cl} {en}\n  {hs}\n  {c["m"]} {L(c["Tb"])} {lc(c["la"])} {lc(c["lb"])} {L(c["gv"])}'
def lawdef(n): l,r=parse(E[n]); return f'/-- `{E[n]}` -/\nabbrev E{n} : Law := ({term(l)}, {term(r)})'
def thm(a,b,c,ce): return f'theorem n_{a}_{b}_{c} : Refutes E{a} E{b} E{c} :=\n  check_sound (c := {lean(ce)}) (by decide +kernel)'
if __name__=='__main__':
    a,b,c=map(int,sys.argv[1:4]); r=run([('q',[law(a),law(b)],law(c))],'100 9 120 5000')['q'][1]; print('--',r[:200])
    ce=make(a,b,c,r); print('-- cases',len(ce['H']),'steps',sum(len(h[0]) for h in ce['H']))
    print('import CheckFinal\nopen Check\nabbrev Refutes (A B C : Law) : Prop := ∃ (M : Type) (op : M → M → M), Models op A ∧ Models op B ∧ ¬ Models op C')
    for n in dict.fromkeys((a,b,c)): print(lawdef(n))
    print(thm(a,b,c,ce)); print(f'#print axioms n_{a}_{b}_{c}')
