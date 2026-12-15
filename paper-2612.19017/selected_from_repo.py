#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Write the paper's 373 selected theories as table rows that map_paper_to_etp.py reads.

Input: data/future-utility/selection/bounded-rewrites-size11-selected-20260921.json from
https://github.com/sreguyal/mathematica-incognita (its "selected" list: name "pair-NNNN", two formulas).
Usage: python3 -I selected_from_repo.py <bounded-rewrites-...json> > selected373.tex
"""
import json, sys

def term(n):
    if n[0] == 'var':
        return n[1]
    assert n[0] == 'op' and n[1] == '⋆', n[:2]
    return '(' + term(n[2]) + ' \\star ' + term(n[3]) + ')'

sel = json.load(open(sys.argv[1]))['selected']
print('\\multicolumn{3}{l}{\\textbf{Selected 373}} \\\\')
for e in sel:
    ax = []
    for f in e['formulas']:
        assert f[0] == 'eq'
        ax.append(term(f[1]) + ' = ' + term(f[2]))
    assert len(ax) == 2
    print('\\texttt{%s} & $%s$ & $%s$ \\\\' % (e['name'].split('-')[1], ax[0], ax[1]))
print(len(sel), file=sys.stderr)
