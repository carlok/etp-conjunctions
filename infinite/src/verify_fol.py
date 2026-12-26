#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""First-order check of the extension lemma for greedy certificates.
r = old partial operation on 'old' elements, satisfying I; a*b undefined; c new; s = r + entries N.
Conjectures: s is functional; s satisfies every clause of I.  Also: I (with functionality, on a partial structure) implies the
Horn forms of the two laws."""
import sys,json,subprocess,os,collections,time
from verify_sim import cert
import tempfile
from lawlib import *
from concurrent.futures import ThreadPoolExecutor
V=lambda x:'V'+x
def horn(law):
    """partial-operation forms of a law, as (body, head)"""
    out=[]
    for X,Y in ((law[0],law[1]),(law[1],law[0])):
        if isinstance(Y,str): continue
        body=[]; memo={}
        def fl(t):
            if isinstance(t,str): return t.upper()
            k=(fl(t[0]),fl(t[1]))
            if k not in memo: memo[k]=f'W{len(memo)}'; body.append(k+(memo[k],))
            return memo[k]
        val=fl(X); u,v=fl(Y[0]),fl(Y[1]); out.append((body,(u,v,val)))
    return out
def fof(name,role,f): return f'fof({name},{role},{f}).'
def cl(body,h,rel,dom,pre=V):
    vs=list(dict.fromkeys([x for A in body for x in A]+list(h))); bv={x for A in body for x in A}
    B=[f'{rel}({",".join(pre(x) for x in A)})' for A in body]+[dom(pre(x)) for x in vs if x not in bv]
    H=f'{pre(h[0])}={pre(h[1])}' if len(h)==2 else f'{rel}({",".join(pre(x) for x in h)})'
    return f'![{",".join(pre(x) for x in vs)}]:(({" & ".join(B) or "$true"})=>{H})'
def problems(a,b,I,N,extra=()):
    old=lambda x:f'old({x})'; new=lambda x:f'(old({x})|{x}=c)'
    fun=([('x','y','z'),('x','y','w')],('z','w'))
    base=[fof('dom','axiom','![X,Y,Z]:(r(X,Y,Z)=>(old(X)&old(Y)&old(Z)))'),fof('ab','axiom','old(a)&old(b)&~old(c)'),fof('und','axiom','![Z]:~r(a,b,Z)')]
    ax=[fof(f'i{k}','axiom',cl(B,h,'r',old)) for k,(B,h) in enumerate([fun]+I)]
    D=['r(X,Y,Z)']
    for eq,cfg,at in N:
        nm=lambda x:{'a':'a','b':'b','c':'c'}.get(x,'U'+x)
        ev=[v for v in dict.fromkeys([x for A in cfg for x in A]+list(at)) if v not in 'abc']; cv={x for A in cfg for x in A}
        C=[f'r({",".join(map(nm,A))})' for A in cfg]+[f'old({nm(v)})' for v in ev if v not in cv]+[f'{q}={nm(x)}' for q,x in zip('XYZ',at)]+(['a=b'] if eq else [])
        D.append((f'?[{",".join(map(nm,ev))}]:' if ev else '')+'('+' & '.join(C)+')')
    sdef=fof('s','axiom','![X,Y,Z]:(s(X,Y,Z)<=>('+' | '.join(f'({d})' for d in D)+'))')
    P=[(f'keep{k}','\n'.join(base+ax+[sdef,fof('g','conjecture',cl(B,h,'s',new))])) for k,(B,h) in enumerate([fun]+I)]
    P.append(('defd','\n'.join(base+ax+[sdef,fof('g','conjecture','s(a,b,c)')])))
    for n in (a,b)+tuple(extra):
        for j,(B,h) in enumerate(horn(parse(E[n]))): P.append((f'law{n}_{j}','\n'.join([ax[k] for k in range(len(ax))]+[fof('dom','axiom','![X,Y,Z]:(r(X,Y,Z)=>(old(X)&old(Y)&old(Z)))'),fof('g','conjecture',cl(B,h,'r',old,pre=lambda x:x))])))
    return P
def prove(p,t=10):
    f=f'{tempfile.gettempdir()}/v_{os.getpid()}_{id(p)}.p'; open(f,'w').write(p+'\n')
    o=subprocess.run(['eprover','-s','--auto',f'--cpu-limit={t}',f],capture_output=True,text=True).stdout
    if 'status Theorem' not in o: o=subprocess.run(['vampire','--mode','casc','-t',f'{3*t}s',f],capture_output=True,text=True).stdout
    os.unlink(f); return 'status Theorem' in o
if __name__=='__main__':
    c=collections.Counter(); t0=time.time(); lim=float(sys.argv[3]) if len(sys.argv)>3 else 1e9; out=open(sys.argv[2],'a')
    done={tuple(json.loads(l)[:3]) for l in open(sys.argv[2])}
    seen={}
    for l in open(sys.argv[1]):
        d=json.loads(l)
        if d['status']!='MODEL' or (d['a'],d['b'],d['c']) in done: continue
        if time.time()-t0>lim: c['not reached']+=1; continue
        I,N=cert(d['line']); key=(d['a'],d['b'],str(I),str(N))
        if key not in seen:
            bad=[n for n,p in problems(d['a'],d['b'],I,N,tuple(d.get('extra',()))) if not prove(p)]; seen[key]=bad
        bad=seen[key]; c['ok' if not bad else 'FAIL']+=1; out.write(json.dumps([d['a'],d['b'],d['c'],bad])+'\n'); out.flush()
        if bad: print(d['a'],d['b'],d['c'],bad,flush=True)
    print(dict(c),'distinct certificates',len(seen))
