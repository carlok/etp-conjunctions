#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Solve the 30 questions of the two-operation pilot exam (arXiv:2612.19017, appendix A.14) independently:
E (30 s) for a proof, Mace4 from size 2 upward for the smallest countermodel, Vampire (60 s) if neither settles it.
Usage: python3 -I exam.py <appendix_two_operation_exam.tex> <workdir>
"""
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

tex, work = sys.argv[1], sys.argv[2]
src = open(tex).read().replace('\\allowbreak', ' ').replace('\\,', ' ')

def tokens(s):
    return re.findall(r'\\star|\\diamond|[A-Za-z_][A-Za-z_0-9]*|[(),=]', s)

def parse(s):
    toks = tokens(s); pos = 0
    def term():
        nonlocal pos
        t = atom()
        while pos < len(toks) and toks[pos] in ('\\star', '\\diamond'):
            op = 'm' if toks[pos] == '\\star' else 'n'; pos += 1
            t = (op, t, atom())
        return t
    def atom():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t == '(':
            r = term(); assert toks[pos] == ')', toks[pos:]; pos += 1; return r
        if pos < len(toks) and toks[pos] == '(':           # function application
            pos += 1; args = [term()]
            while toks[pos] == ',':
                pos += 1; args.append(term())
            assert toks[pos] == ')'; pos += 1
            return ('f' + t,) + tuple(args)
        return t
    l = term(); assert toks[pos] == '=', toks[pos:]; pos += 1; r = term(); assert pos == len(toks), toks[pos:]
    return l, r

def vars_of(t, acc):
    if isinstance(t, str): acc.add(t)
    else:
        for a in t[1:]: vars_of(a, acc)
    return acc

def tp(t):
    return t.upper() if isinstance(t, str) else f"{t[0]}({','.join(tp(a) for a in t[1:])})"

def ladr(t):
    return t if isinstance(t, str) else f"{t[0]}({','.join(ladr(a) for a in t[1:])})"

def fof(name, role, eq):
    l, r = eq; vs = sorted(vars_of(l, set()) | vars_of(r, set()))
    q = f"![{','.join(v.upper() for v in vs)}]: " if vs else ''
    return f"fof({name}, {role}, {q}{tp(l)} = {tp(r)})."

axioms = {}
for k in (1, 2, 3):
    m = re.search(r'\$A_%d:\$\s*\$(.*?)\$' % k, src)
    axioms[k] = parse(m.group(1))

blocks = re.split(r'\\paragraph\{Question (\d+)\}', src)[1:]
Q = []
for i in range(0, len(blocks), 2):
    num, body = int(blocks[i]), blocks[i + 1]
    qid = re.findall(r'Question ID: (\w+)', blocks[i - 1] if i else src.split('\\paragraph{Question 1}')[0])
    defs, extra, drop = [], [], None
    for m in re.finditer(r'Define \$(.*?)\$', body):
        defs.append(parse(m.group(1)))
    m = re.search(r'Additional laws.*?\\par\s*\$(.*?)\$', body, re.S)
    if m: extra.append(parse(m.group(1)))
    m = re.search(r'do not assume \$A_(\d)\$', body)
    if m: drop = int(m.group(1))
    goal = parse(re.findall(r'\$(.*?)\$\\par', body)[-1])
    Q.append(dict(q=num, defs=defs, extra=extra, drop=drop, goal=goal))
assert len(Q) == 30, len(Q)

def run(q):
    name = os.path.join(work, f"q{q['q']:02d}")
    ax = [axioms[k] for k in (1, 2, 3) if k != q['drop']] + q['defs'] + q['extra']
    with open(name + '.p', 'w') as f:
        for j, e in enumerate(ax): f.write(fof(f'a{j}', 'axiom', e) + '\n')
        f.write(fof('g', 'conjecture', q['goal']) + '\n')
    res = dict(q=q['q'], drop=q['drop'], n_defs=len(q['defs']), n_extra=len(q['extra']))
    o = subprocess.run(['eprover', '--auto', '-s', '--cpu-limit=30', name + '.p'], capture_output=True, text=True).stdout
    m = re.search(r'SZS status (\w+)', o); res['E'] = m.group(1) if m else 'none'
    if res['E'] == 'Theorem':
        res['answer'] = 'follows'; return res
    with open(name + '.in', 'w') as f:
        f.write('assign(max_seconds, 120).\nassign(start_size, 2).\nassign(end_size, 8).\nformulas(assumptions).\n')
        for e in ax: f.write(f'{ladr(e[0])} = {ladr(e[1])}.\n')
        f.write(f"end_of_list.\nformulas(goals).\n{ladr(q['goal'][0])} = {ladr(q['goal'][1])}.\nend_of_list.\n")
    mo = subprocess.run(['mace4', '-f', name + '.in'], capture_output=True, text=True).stdout
    open(name + '.mace4.out', 'w').write(mo)
    m = re.search(r'interpretation\( (\d+),', mo)
    if m:
        res['answer'] = 'does_not_follow'; res['min_size'] = int(m.group(1)); return res
    vo = subprocess.run(['vampire', '-t', '60', name + '.p'], capture_output=True, text=True).stdout
    m = re.search(r'SZS status (\w+)', vo); res['vampire'] = m.group(1) if m else 'none'
    res['answer'] = 'follows' if res['vampire'] == 'Theorem' else 'unresolved'
    return res

with ThreadPoolExecutor(8) as ex:
    R = list(ex.map(run, Q))
json.dump(R, open(os.path.join(work, 'exam_results.json'), 'w'), indent=1)
from collections import Counter
print(Counter(r['answer'] for r in R))
print('min countermodel sizes:', sorted(Counter(r.get('min_size') for r in R if 'min_size' in r).items()))
for r in R: print(r)
