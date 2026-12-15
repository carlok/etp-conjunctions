# SPDX-License-Identifier: Apache-2.0
"""Check every countermodel in prover output with the independent tree-walking evaluator.

  verify_models.py [--hex-out FILE] RESULTS.jsonl [RESULTS.jsonl ...]

For each record with status CounterModel, the model is fed to `build/cpu_ref eval --generic`;
the record passes if laws a and b hold and law c fails in it. Prints counts and exits 1 on any failure.
With --hex-out, the distinct law vectors of the verified models are written there (census --hex input).
"""
import json
import subprocess
import sys

args = sys.argv[1:]
hex_out = None
if args and args[0] == "--hex-out":
    hex_out, args = args[1], args[2:]
recs = []
for p in args:
    for line in open(p):
        r = json.loads(line)
        if r.get("status") == "CounterModel":
            recs.append(r)
if not recs:
    print("countermodels 0")
    sys.exit(0)
inp = "".join(f"{len(r['model'])} " + " ".join(str(x) for row in r["model"] for x in row) + "\n" for r in recs)
out = subprocess.run(["build/cpu_ref", "eval", "--generic"], input=inp, capture_output=True, text=True, check=True).stdout.split()
assert len(out) == len(recs)


def bit(h, k):  # law E_k, k 1-based
    i = k - 1
    return (int(h[8 * (i // 32):8 * (i // 32) + 8], 16) >> (i % 32)) & 1


bad = [(r["a"], r["b"], r["c"]) for r, h in zip(recs, out) if not (bit(h, r["a"]) and bit(h, r["b"]) and not bit(h, r["c"]))]
sizes = {}
for r in recs:
    sizes[len(r["model"])] = sizes.get(len(r["model"]), 0) + 1
print(f"countermodels {len(recs)} verified {len(recs) - len(bad)} failed {len(bad)} sizes {dict(sorted(sizes.items()))}")
if bad:
    print("failed:", bad[:20])
    sys.exit(1)
if hex_out:
    hs = sorted(set(out))
    open(hex_out, "w").write("".join(h + "\n" for h in hs))
    print(f"wrote {len(hs)} distinct vectors to {hex_out}")
