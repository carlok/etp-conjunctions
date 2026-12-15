#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Copy files to and from a Runpod pod through the REST v2 exec endpoint (for pods without a public IP).

  pod_xfer.py put POD_ID LOCAL REMOTE
  pod_xfer.py get POD_ID REMOTE LOCAL
  pod_xfer.py run POD_ID 'SHELL CMD'      (prints stdout/stderr; <= 25 s per call)

The API key comes from RUNPOD_API_KEY and is never printed. Files travel base64-encoded:
put sends up to 250 arguments of 4,000 characters per call; get reads 700,000-byte slices (stdout cap 1 MiB).
Both ends compare sha256 and the command fails on a mismatch.
"""
import base64
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import runpod_ctl as R  # noqa: E402


def ex(pod, argv, timeout=25):
    st, r = R.call("POST", f"/pods/{pod}/exec", body={"command": argv, "timeoutSeconds": timeout})
    if st != 200 or not isinstance(r, dict) or "stdout" in r and r.get("timedOut"):
        raise SystemExit(R.scrub(f"exec failed: HTTP {st} {str(r)[:500]}"))
    return r


def sh(pod, cmd, *args):
    return ex(pod, ["sh", "-c", cmd, "sh", *args])


def put(pod, local, remote):
    data = open(local, "rb").read()
    h = hashlib.sha256(data).hexdigest()
    b = base64.b64encode(data).decode()
    tmp = remote + ".b64"
    sh(pod, 'mkdir -p "$(dirname "$1")" && : > "$1"', tmp)
    per = 250 * 4000
    for off in range(0, len(b), per):
        part = b[off:off + per]
        args = [part[i:i + 4000] for i in range(0, len(part), 4000)]
        r = sh(pod, 'f="$1"; shift; printf %s "$@" >> "$f"', tmp, *args)
        if r.get("exitCode") != 0:
            raise SystemExit(f"append failed at {off}: {r.get('stderr', '')[:300]}")
    r = sh(pod, 'base64 -d "$1" > "$2" && rm -f "$1" && sha256sum "$2" | cut -d" " -f1', tmp, remote)
    got = r.get("stdout", "").strip()
    if got != h:
        raise SystemExit(f"sha256 mismatch for {remote}: local {h} remote {got}")
    print(f"put {local} -> {remote} {len(data)} bytes sha256 {h}")


def get(pod, remote, local):
    r = sh(pod, 'stat -c %s "$1" && sha256sum "$1" | cut -d" " -f1', remote)
    lines = r.get("stdout", "").split()
    if r.get("exitCode") != 0 or len(lines) < 2:
        raise SystemExit(f"cannot stat {remote}: {r.get('stderr', '')[:300]}")
    size, h = int(lines[0]), lines[1]
    out = bytearray()
    step = 700000
    for off in range(0, size, step):
        r = sh(pod, 'tail -c +"$2" "$1" | head -c "$3" | base64 -w0', remote, str(off + 1), str(step))
        if r.get("truncated"):
            raise SystemExit("stdout truncated")
        out += base64.b64decode(r["stdout"])
    if hashlib.sha256(out).hexdigest() != h or len(out) != size:
        raise SystemExit(f"sha256 mismatch for {remote}")
    open(local, "wb").write(out)
    print(f"get {remote} -> {local} {size} bytes sha256 {h}")


def main():
    cmd, pod = sys.argv[1], sys.argv[2]
    if cmd == "put":
        put(pod, sys.argv[3], sys.argv[4])
    elif cmd == "get":
        get(pod, sys.argv[3], sys.argv[4])
    elif cmd == "run":
        r = sh(pod, sys.argv[3])
        print(R.scrub(f"exit {r.get('exitCode')} timedOut {r.get('timedOut')}"))
        print(R.scrub(r.get("stdout", "")[-6000:]))
        if r.get("stderr"):
            print(R.scrub("STDERR: " + r["stderr"][-3000:]))
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
