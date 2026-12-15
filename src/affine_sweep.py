#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Law vectors of the affine magmas x ◇ y = a·x + b·y + c (mod n), computed symbolically.

  affine_sweep.py EQUATIONS.txt NLO NHI OUTPREFIX          (Z_n, n = NLO..NHI)
  affine_sweep.py EQUATIONS.txt gf Q1,Q2,... OUTPREFIX      (finite fields GF(q), q a prime power)

In an affine magma every term is a linear form sum_v k_v·v + k_0 (mod n) whose coefficients depend on a, b, c;
a law holds iff both sides have the same coefficient for every variable and the same constant, mod n.
All (a, b, c) for one n are evaluated at once with numpy. Distinct vectors (first parameters in the order
n, a, b, c) go to OUTPREFIX.tsv ("n<TAB>affine<TAB>a,b,c<TAB>table<TAB>hex", the family_sweep format) and
OUTPREFIX.hex. These vectors are not used as evidence by themselves: every countermodel taken from them
is re-checked by brute force (src/check_facts.py).
"""
import sys

import numpy as np

sys.path.insert(0, __import__("os").path.dirname(__file__))
import laws as lawmod  # noqa: E402


IRRED = {4: (2, [1, 1, 1]), 8: (2, [1, 1, 0, 1]), 9: (3, [1, 0, 1]), 16: (2, [1, 1, 0, 0, 1]),
         25: (5, [3, 0, 1]), 27: (3, [1, 2, 0, 1]), 32: (2, [1, 0, 1, 0, 0, 1]), 49: (7, [1, 0, 1]),
         64: (2, [1, 1, 0, 0, 0, 0, 1])}  # q: (p, coefficients of a monic irreducible, low degree first)


def ring(kind, q):
    """Addition and multiplication tables (q x q) of Z_q or GF(q); elements are 0..q-1."""
    if kind == "zn":
        g = np.arange(q)
        return (g[:, None] + g[None, :]) % q, (g[:, None] * g[None, :]) % q
    p, f = IRRED[q]
    k = len(f) - 1
    dig = lambda x: [(x // p ** i) % p for i in range(k)]  # noqa: E731
    num = lambda d: sum(c * p ** i for i, c in enumerate(d))  # noqa: E731
    add = np.array([[num([(u + v) % p for u, v in zip(dig(x), dig(y))]) for y in range(q)] for x in range(q)])
    mul = np.zeros((q, q), dtype=np.int64)
    for x in range(q):
        for y in range(q):
            prod = [0] * (2 * k - 1)
            for i, u in enumerate(dig(x)):
                for j, v in enumerate(dig(y)):
                    prod[i + j] = (prod[i + j] + u * v) % p
            for d in range(2 * k - 2, k - 1, -1):  # reduce by the monic f
                c = prod[d]
                if c:
                    for i in range(k + 1):
                        prod[d - k + i] = (prod[d - k + i] - c * f[i]) % p
            mul[x, y] = num(prod[:k])
    assert all((mul[x, 1:] == 1).sum() == 1 for x in range(1, q)), f"GF({q}) table is not a field"
    return add, mul


def term_form(t, A, B, C, R, cache):
    """Return (dict var -> coefficient array, constant array) for term t; R = (add, mul) tables."""
    add, mul = R
    if isinstance(t, str):
        return {t: np.ones_like(A)}, np.zeros_like(A)
    key = id(t)
    if key in cache:
        return cache[key]
    ls, lc = term_form(t[0], A, B, C, R, cache)
    rs, rc = term_form(t[1], A, B, C, R, cache)
    co = {}
    for v, k in ls.items():
        co[v] = mul[A, k]
    for v, k in rs.items():
        co[v] = add[co[v], mul[B, k]] if v in co else mul[B, k]
    const = add[add[mul[A, lc], mul[B, rc]], C]
    cache[key] = (co, const)
    return co, const


def main():
    eqp, outp = sys.argv[1], sys.argv[4]
    if sys.argv[2] == "gf":
        kind, ns = "gf", [int(x) for x in sys.argv[3].split(",")]
    else:
        kind, ns = "zn", list(range(int(sys.argv[2]), int(sys.argv[3]) + 1))
    L = lawmod.parse_file(eqp)
    assert len(L) == 4694 and L[0]["id"] == 1
    seen = {}
    with open(outp + ".tsv", "w") as ft, open(outp + ".hex", "w") as fh:
        for n in ns:
            R = ring(kind, n)
            add, mul = R
            g = np.arange(n, dtype=np.int64)
            A, B, C = (x.ravel() for x in np.meshgrid(g, g, g, indexing="ij"))
            bits = np.zeros((A.size, 4694), dtype=bool)
            for i, d in enumerate(L):
                cache = {}
                lco, lcs = term_form(d["lhs"], A, B, C, R, cache)
                rco, rcs = term_form(d["rhs"], A, B, C, R, cache)
                ok = lcs == rcs
                z = np.zeros_like(A)
                for v in set(lco) | set(rco):
                    ok &= lco.get(v, z) == rco.get(v, z)
                bits[:, i] = ok
            packed = np.packbits(bits, axis=1, bitorder="little")  # law E_k = bit (k-1)
            pad = np.zeros((A.size, 147 * 4 - packed.shape[1]), dtype=np.uint8)
            words = np.concatenate([packed, pad], axis=1).view("<u4")
            new = 0
            for r in range(A.size):
                hx = "".join(f"{w:08x}" for w in words[r])
                if hx in seen:
                    continue
                a, b, c = int(A[r]), int(B[r]), int(C[r])
                seen[hx] = (n, a, b, c)
                tab = " ".join(str(add[add[mul[a, x], mul[b, y]], c]) for x in range(n) for y in range(n))
                fam = "affine" if kind == "zn" else f"gf{n}affine"
                ft.write(f"{n}\t{fam}\t{a},{b},{c}\t{tab}\t{hx}\n")
                fh.write(hx + "\n")
                new += 1
            print(f"n={n} params={A.size} new_vectors={new} total={len(seen)}", flush=True)


if __name__ == "__main__":
    main()
