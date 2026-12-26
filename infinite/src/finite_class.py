#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""For facts refuted by an infinite greedy model: does Vampire + (injective <=> surjective for L_a,R_a,S) prove them for finite magmas?"""
import sys,json,subprocess,os,time,random,collections
import tempfile
from lawlib import *
# usage: finite_class.py SECONDS_PER_FACT out.jsonl TOTAL_SECONDS solved.jsonl [...]   (needs vampire on PATH; proofs go to finproofs.jsonl)
def ts(t): return t.upper() if isinstance(t,str) else f'm({ts(t[0])},{ts(t[1])})'
def lw(n,role):
    l,r=parse(E[n]); vs=sorted(set(c for c in ts(l)+ts(r) if c.isupper())); return f'fof(e{n}{role[0]},{role},![{",".join(vs)}]:({ts(l)}={ts(r)})).'
INJ="(![Y1,Y2]: ({f1} = {f2} => Y1 = Y2))"; SUR="(![W]: ?[Y]: {f} = W)"
def ma(name,f,params=""):
    inj=INJ.format(f1=f.replace("Y","Y1"),f2=f.replace("Y","Y2")); sur=SUR.format(f=f); q=f"![{params}]: " if params else ""
    return [f"fof(fin_{name}_is,axiom,{q}({inj} => {sur})).",f"fof(fin_{name}_si,axiom,{q}({sur} => {inj}))."]
FIN=ma("L","m(A,Y)","A")+ma("R","m(Y,A)","A")+ma("S","m(Y,Y)")
def fin(a,b,c,T):
    p=f'{tempfile.gettempdir()}/fc_{os.getpid()}.p'; open(p,'w').write('\n'.join([lw(a,'axiom'),lw(b,'axiom')]+FIN+[lw(c,'conjecture')])+'\n')
    o=subprocess.run(['vampire','--mode','casc','-t',f'{T}s','--proof','tptp',p],capture_output=True,text=True).stdout; os.unlink(p)
    return ('status Theorem' in o or 'ContradictoryAxioms' in o),o
if __name__=='__main__':
    T=int(sys.argv[1]); out=sys.argv[2]; lim=float(sys.argv[3]); t0=time.time(); open(out,'a').close()
    done={tuple(d['f']) for d in map(json.loads,open(out))}; F={}
    for f in sys.argv[4:]:
        for d in map(json.loads,open(f)): F[d['a'],d['b'],d['c']]=d.get('set','')
    K=[k for k in F if k not in done]; random.seed(4); random.shuffle(K); K.sort(key=lambda k:F[k]!='collapse')
    c=collections.Counter(); g=open(out,'a')
    for k in K:
        if time.time()-t0>lim: break
        t=time.time(); ok,o=fin(*k,T); c[F[k],ok]+=1; g.write(json.dumps(dict(f=k,set=F[k],fin=ok,T=T,t=round(time.time()-t,2)))+'\n'); g.flush()
        if ok: open('finproofs.jsonl','a').write(json.dumps(dict(f=k,proof=o))+'\n')
    print(dict(c),len(K))
