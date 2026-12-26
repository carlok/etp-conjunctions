#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""ETP law parser, linear-model relations of a law, and the driver of the C++ greedy engine.

Paths: ETP_EQUATIONS (default ../../vendor/equational_theories/data/equations.txt) and the build directory ../build."""
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor

HERE=os.path.dirname(os.path.abspath(__file__))
EQ=os.environ.get('ETP_EQUATIONS',os.path.join(HERE,'..','..','vendor','equational_theories','data','equations.txt'))
BUILD=os.path.join(HERE,'..','build')
def load(path=EQ):
    return {i+1:l.strip() for i,l in enumerate(open(path,encoding='utf8')) if l.strip()}
def parse_term(s):
    toks=re.findall(r'[()◇]|[a-z]',s); pos=0
    def atom():
        nonlocal pos
        t=toks[pos]; pos+=1
        if t=='(':
            r=expr(); assert toks[pos]==')'; pos+=1; return r
        assert t.isalpha(),t
        return t
    def expr():
        nonlocal pos
        l=atom()
        while pos<len(toks) and toks[pos]=='◇':
            pos+=1; r=atom(); l=(l,r)
        return l
    r=expr(); assert pos==len(toks),s
    return r
def parse(s):
    l,r=s.split('='); return parse_term(l),parse_term(r)
def coefs(t,path='',out=None):
    """variable -> {word: multiplicity}; word is the path from the root, L='a', R='b'"""
    if out is None: out={}
    if isinstance(t,str):
        d=out.setdefault(t,{}); d[path]=d.get(path,0)+1
    else:
        coefs(t[0],path+'a',out); coefs(t[1],path+'b',out)
    return out
def nodes(t,path='',out=None):
    """paths of internal nodes: the constant term of x*y=ax+by+c is sum(path)*c"""
    if out is None: out={}
    if not isinstance(t,str):
        out[path]=out.get(path,0)+1
        nodes(t[0],path+'a',out); nodes(t[1],path+'b',out)
    return out
def sub(p,q):
    r=dict(p)
    for w,c in q.items():
        r[w]=r.get(w,0)-c
        if r[w]==0: del r[w]
    return r
def relations(law):
    l,r=law; L=coefs(l); R=coefs(r)
    rels=[]
    for v in sorted(set(L)|set(R)):
        p=sub(L.get(v,{}),R.get(v,{}))
        if p and p not in rels: rels.append(p)
    return rels
def const_rel(law):
    return sub(nodes(law[0]),nodes(law[1]))
def fmt(p):
    return ' + '.join(f"{c}*{w or '1'}" for w,c in sorted(p.items(),key=lambda t:(len(t[0]),t[0]))) or '0'

E=load()
ENGINE=os.path.join(BUILD,'greedy_complete')
def mir(t): return t if isinstance(t,str) else (mir(t[1]),mir(t[0]))
def pre(t): return t if isinstance(t,str) else '*'+pre(t[0])+pre(t[1])
def law(n,dual=False,_c={}):
    """law n in the engine's prefix syntax, e.g. E73 -> x=*y*y*xy"""
    if (n,dual) not in _c:
        l,r=parse(E[n])
        if dual: l,r=mir(l),mir(r)
        _c[n,dual]=pre(l)+'='+pre(r)
    return _c[n,dual]
def run(jobs,cfg='80 7 80 2000',env=None,P=2,chunk=None):
    """jobs: list of (id, [laws or '!rules'], goal). cfg: max clauses, max body, max entries, ms.
    Returns id -> (status, full output line); status is MODEL, PROVED or LIM:reason."""
    inp='\n'.join(f'{i} {cfg} | {" ; ".join(ls)} | {g}' for i,ls,g in jobs)
    chunk=chunk or max(1,min(50,len(jobs)//(P*8)+1))
    lines=inp.split('\n') if jobs else []; e=dict(os.environ,**(env or {}))
    def part(i): return subprocess.run([ENGINE],input='\n'.join(lines[i:i+chunk])+'\n',capture_output=True,text=True,env=e).stdout
    with ThreadPoolExecutor(P) as ex: out=''.join(ex.map(part,range(0,len(lines),chunk)))
    r={}
    for l in out.splitlines():
        f=l.split(' ',2)
        if len(f)>=2: r[f[0]]=(f[1],l)
    return r
if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:]):
        print(n,E[n],' | ',' ; '.join(map(fmt,relations(parse(E[n])))),' | c:',fmt(const_rel(parse(E[n]))))
