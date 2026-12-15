#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Re-evaluate the Mace4 countermodels of exam.py: assumptions hold, goal fails. Defined operations are expanded
from their definitions, so only the two tables m (⋆) and n (◇) are read from Mace4's output.
Usage: python3 -I exam_check.py <appendix_two_operation_exam.tex> <workdir>
"""
import itertools, json, os, re, sys
tex, work = sys.argv[1], sys.argv[2]
src = open(tex).read().replace('\\allowbreak', ' ').replace('\\,', ' ')

def parse(s):
    """Own recursive-descent parser: terms over \\star (m), \\diamond (n), and named functions."""
    s = s.replace('\\star', '*').replace('\\diamond', '#').replace(' ', '')
    i = 0
    def term():
        nonlocal i
        t = atom()
        while i < len(s) and s[i] in '*#':
            op = 'm' if s[i] == '*' else 'n'; i += 1
            t = (op, t, atom())
        return t
    def atom():
        nonlocal i
        if s[i] == '(':
            i += 1; t = term(); assert s[i] == ')'; i += 1; return t
        j = i
        while i < len(s) and s[i].isalpha(): i += 1
        name = s[j:i]
        if i < len(s) and s[i] == '(':
            i += 1; args = [term()]
            while s[i] == ',': i += 1; args.append(term())
            assert s[i] == ')'; i += 1
            return ('f' + name,) + tuple(args)
        return name
    l = term(); assert s[i] == '='; i += 1; r = term(); assert i == len(s), s[i:]
    return l, r

def vars_of(t, acc):
    if isinstance(t, str): acc.add(t)
    else:
        for a in t[1:]: vars_of(a, acc)
    return acc

def table(out, op, n):
    m = re.search(op + r'\(_,_\), \[([\d,\s]+)\]', out)
    v = [int(x) for x in m.group(1).replace(',', ' ').split()]
    return v

def ev(t, env, M, N, n, defs):
    if isinstance(t, str): return env[t]
    args = [ev(a, env, M, N, n, defs) for a in t[1:]]
    if t[0] == 'm': return M[args[0] * n + args[1]]
    if t[0] == 'n': return N[args[0] * n + args[1]]
    params, body = defs[t[0]]
    return ev(body, dict(zip(params, args)), M, N, n, defs)

def holds(eq, M, N, n, defs):
    l, r = eq; vs = sorted(vars_of(l, set()) | vars_of(r, set()))
    return all(ev(l, dict(zip(vs, c)), M, N, n, defs) == ev(r, dict(zip(vs, c)), M, N, n, defs)
               for c in itertools.product(range(n), repeat=len(vs)))

axioms = {k: parse(re.search(r'\$A_%d:\$\s*\$(.*?)\$' % k, src).group(1)) for k in (1, 2, 3)}
blocks = re.split(r'\\paragraph\{Question (\d+)\}', src)[1:]
R = {r['q']: r for r in json.load(open(os.path.join(work, 'exam_results.json')))}
bad = checked = 0
for i in range(0, len(blocks), 2):
    q, body = int(blocks[i]), blocks[i + 1]
    if R[q]['answer'] != 'does_not_follow': continue
    defs = {}
    for m in re.finditer(r'Define \$(.*?)\$', body):
        l, r = parse(m.group(1)); defs[l[0]] = ([a for a in l[1:]], r)
    extra = [parse(m.group(1)) for m in re.finditer(r'Additional laws.*?\\par\s*\$(.*?)\$', body, re.S)]
    drop = re.search(r'do not assume \$A_(\d)\$', body); drop = int(drop.group(1)) if drop else None
    goal = parse(re.findall(r'\$(.*?)\$\\par', body)[-1])
    out = open(os.path.join(work, f'q{q:02d}.mace4.out')).read()
    n = int(re.search(r'interpretation\( (\d+),', out).group(1))
    M, N = table(out, 'm', n), table(out, 'n', n)
    ok = all(holds(axioms[k], M, N, n, defs) for k in (1, 2, 3) if k != drop) and all(holds(e, M, N, n, defs) for e in extra) \
        and not holds(goal, M, N, n, defs)
    checked += 1; bad += not ok
    if not ok: print('BAD', q)
print('countermodels checked', checked, 'bad', bad)
