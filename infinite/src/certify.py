#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Certify many greedy models in Lean, smallest first.

  certify.py solved.jsonl status.jsonl SECONDS [LIMIT_PER_FILE]     run after `lake build` in ../lean

Writes modules ../lean/Certs/New_*.lean and one status line per fact. A fact counts as certified only if Lean reports that
its theorem depends on exactly propext, Classical.choice and Quot.sound. Restartable: facts in status.jsonl are skipped."""
import json,os,re,signal,subprocess,sys,time
import make_cert as M
src,dst,lim=sys.argv[1],sys.argv[2],float(sys.argv[3]); per=float(sys.argv[4]) if len(sys.argv)>4 else 900
LEAN=os.path.join(M.HERE,'..','lean'); os.makedirs(os.path.join(LEAN,'Certs'),exist_ok=True); t0=time.time(); open(dst,'a').close()
done={tuple(d['f']) for d in map(json.loads,open(dst))}; D=[]
for d in map(json.loads,open(src)):
    k=(d['a'],d['b'],d['c'])
    if d['status']=='MODEL' and k not in done and '%' not in d['line']:
        I,N=M.cert(d['line']); D.append((sum((len(N)+1)**len(b) for b,h in I),k,d['line']))
D.sort(key=lambda t:t[0]); out=open(dst,'a'); batch=[]; tot=[0,0]
class TooLong(Exception): pass
def alarm(*a): raise TooLong
signal.signal(signal.SIGALRM,alarm)
def flush():
    if not batch: return
    nm='New_'+'_'.join(map(str,batch[0][0])); body='import Laws\nnamespace ETP\nopen Check\n\n'+'\n\n'.join(M.thm(*k,c) for k,c in batch)+'\n\nend ETP\n'
    path=os.path.join(LEAN,'Certs',nm+'.lean'); chk=os.path.join(LEAN,'Certs',nm+'.check'); open(path,'w').write(body)
    open(chk,'w').write(body+''.join('#print axioms ETP.n_%d_%d_%d\n'%k for k,_ in batch))
    try: o=subprocess.run(['lake','env','lean',os.path.join('Certs',nm+'.check')],cwd=LEAN,capture_output=True,text=True,timeout=per).stdout
    except subprocess.TimeoutExpired: o=''
    os.remove(chk); ok=set(re.findall(r"'ETP\.n_(\d+_\d+_\d+)' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]",o))
    for k,c in batch: g='_'.join(map(str,k)) in ok; tot[not g]+=1; out.write(json.dumps(dict(f=k,ok=g,file=nm))+'\n')
    if len(ok)<len(batch): os.remove(path)      # keep only modules in which every theorem was accepted
    out.flush(); batch.clear()
size=0
for est,k,line in D:
    if time.time()-t0>lim: break
    try: signal.alarm(600); c=M.make(*k,line); signal.alarm(0)
    except (TooLong,M.Fail): signal.alarm(0); tot[1]+=1; out.write(json.dumps(dict(f=k,ok=False,err='certificate generation'))+'\n'); continue
    batch.append((k,c)); size+=len(c['H'])
    if size>600 or len(batch)>=60: flush(); size=0
flush(); print('certified',tot[0],'failed',tot[1])
