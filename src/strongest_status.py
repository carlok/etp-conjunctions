#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Status of every strongest guess, through the base fact its descent ends at.

  strongest_status.py DESCENT_MAP OUT.tsv STATUS.tsv [STATUS.tsv ...]

DESCENT_MAP: lines "repA repB repC baseA baseB" (census with CENSUS_DESCENT_MAP set).
STATUS.tsv: summarize.py output "A B C status method ..." for facts that were attacked (base facts, or strongest
facts attacked directly). A strongest fact takes its own status when it was attacked itself, else its base fact's.
OUT.tsv: "repA repB repC baseA baseB status" with status
  proved      the fact, or its base fact, is proved (A ⇒ baseA and B ⇒ baseB in ETP's graph)
  refuted / open             the fact itself was attacked and refuted / left open
  base-refuted / base-open   the base fact was attacked and refuted / left open (says nothing definite here)
  untried     the base fact was not attacked
Prints counts, split into collapse (C = E2) and non-collapse, and by maxorder = the largest law order of the pair
(of its class representatives, ETP numbering: order 0 is E1–E2, 1 is E3–E7, 2 is E8–E46, 3 is E47–E410, 4 the rest).
"""
import collections
import sys


def order(rep):
    return 0 if rep <= 2 else 1 if rep <= 7 else 2 if rep <= 46 else 3 if rep <= 410 else 4


def main():
    mp, outp, stps = sys.argv[1], sys.argv[2], sys.argv[3:]
    st = {}
    for stp in stps:
        for line in open(stp):
            x = line.split()
            a, b = sorted((int(x[0]), int(x[1])))
            k = (a, b, int(x[2]))
            if st.get(k) != "proved":
                st[k] = x[3]
    cnt = collections.Counter()
    with open(outp, "w") as fo:
        for line in open(mp):
            ra, rb, rc, ba, bb = map(int, line.split())
            d = st.get((min(ra, rb), max(ra, rb), rc))
            bs = st.get((min(ba, bb), max(ba, bb), rc))
            if d == "refuted" and bs == "proved":
                s = "CONFLICT"  # a proof of the base fact proves this fact: must never happen
            elif d == "proved" or bs == "proved":
                s = "proved"
            elif d is not None:
                s = d
            else:
                s = "untried" if bs is None else "base-" + bs
            fo.write(f"{ra} {rb} {rc} {ba} {bb} {s}\n")
            kind = "collapse" if rc == 2 else "noncollapse"
            o = max(order(ra), order(rb))
            cnt[(kind, s)] += 1
            cnt[(kind, f"maxorder={o}", s)] += 1
    for k in sorted(cnt, key=str):
        print(*k, cnt[k])
    if any("CONFLICT" in k for k in cnt):
        sys.exit(1)


if __name__ == "__main__":
    main()
