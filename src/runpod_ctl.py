#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Minimal Runpod REST v2 client for this project (https://api.runpod.io/v2).

The API key is read from the environment variable RUNPOD_API_KEY and is never printed:
every line of output passes through scrub(). Responses are reduced to the fields we need
(pod env is never printed).

  runpod_ctl.py price                     4090 price/availability (community)
  runpod_ctl.py balance                   account balance
  runpod_ctl.py list                      pods and network volumes (id, name, status, cost)
  runpod_ctl.py create BODY.json          create a pod; prints id
  runpod_ctl.py get ID                    status, ssh.direct, cost, stopAt, restarts
  runpod_ctl.py exec ID 'SHELL CMD'       run one command in the pod (<= 25 s); never use it to print env
  runpod_ctl.py terminate ID              DELETE the pod
  runpod_ctl.py billing [ID]              pod billing history (last 2 days)
"""
import json
import os
import sys
import urllib.error
import urllib.parse
import urllib.request

BASE = "https://api.runpod.io/v2"
KEY = os.environ.get("RUNPOD_API_KEY", "").strip()


def scrub(s):
    s = str(s)
    return s.replace(KEY, "[REDACTED]") if KEY else s


def out(*a):
    print(scrub(" ".join(str(x) for x in a)))


def call(method, path, body=None, query=None):
    if not KEY:
        sys.exit("RUNPOD_API_KEY not set")
    url = BASE + path + ("?" + urllib.parse.urlencode(query, safe=",") if query else "")
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(url, data=data, method=method)
    req.add_header("Authorization", "Bearer " + KEY)
    req.add_header("Accept", "application/json")
    if data is not None:
        req.add_header("Content-Type", "application/json")
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            raw = r.read().decode()
            return r.status, (json.loads(raw) if raw.strip() else None)
    except urllib.error.HTTPError as e:
        raw = e.read().decode(errors="replace")
        try:
            return e.code, json.loads(raw)
        except Exception:
            return e.code, {"raw": raw[:2000]}


def pod_summary(p):
    keep = {k: p.get(k) for k in ("id", "name", "status", "image", "disk", "cost", "cloud", "dataCenterId",
                                  "cudaVersion", "stopAt", "restarts", "createdAt", "startedAt", "mounts", "ports")}
    keep["gpu"] = p.get("gpu")
    ssh = (p.get("ssh") or {}).get("direct")
    keep["ssh_direct"] = {k: ssh.get(k) for k in ("host", "port", "username")} if ssh else None
    return keep


def main():
    cmd = sys.argv[1]
    if cmd == "price":
        st, r = call("GET", "/catalog/gpus/" + urllib.parse.quote("NVIDIA GeForce RTX 4090"),
                     query=dict({"include": "AVAILABILITY", "product": "POD", "cloud": "COMMUNITY"},
                                **({"minVcpuCountPerGpu": os.environ["MIN_VCPU"]} if os.environ.get("MIN_VCPU") else {})))
        if st != 200:
            out("HTTP", st, json.dumps(r)[:1500])
            return 1
        out(json.dumps({k: r.get(k) for k in ("id", "price", "availability", "maxCount")}))
        dcs = r.get("dataCenters") or []
        out("dataCenters:", json.dumps(dcs)[:1500])
    elif cmd == "balance":
        st, r = call("GET", "/billing/balance")
        out("HTTP", st, json.dumps(r))
    elif cmd == "list":
        st, r = call("GET", "/pods")
        pods = r.get("pods", r.get("data", r)) if isinstance(r, dict) else r
        out("pods HTTP", st, json.dumps([{k: p.get(k) for k in ("id", "name", "status", "cost")} for p in (pods or [])]))
        st, r = call("GET", "/network-volumes")
        vols = r.get("networkVolumes", r.get("data", r)) if isinstance(r, dict) else r
        out("network-volumes HTTP", st, json.dumps(vols)[:1500])
    elif cmd == "create":
        body = json.load(open(sys.argv[2]))
        st, r = call("POST", "/pods", body=body)
        if st not in (200, 201):
            out("HTTP", st, json.dumps(r)[:3000])
            return 1
        out("HTTP", st, json.dumps(pod_summary(r)))
    elif cmd == "get":
        st, r = call("GET", "/pods/" + sys.argv[2])
        out("HTTP", st, json.dumps(pod_summary(r) if st == 200 else r)[:3000])
    elif cmd == "exec":
        st, r = call("POST", "/pods/" + sys.argv[2] + "/exec",
                     body={"command": ["sh", "-c", sys.argv[3]], "timeoutSeconds": 25})
        if isinstance(r, dict) and "stdout" in r:
            out("HTTP", st, "exit", r.get("exitCode"), "timedOut", r.get("timedOut"))
            out(r.get("stdout", "")[-4000:])
            out("STDERR:", r.get("stderr", "")[-2000:])
        else:
            out("HTTP", st, json.dumps(r)[:2000])
    elif cmd == "terminate":
        st, r = call("DELETE", "/pods/" + sys.argv[2])
        out("HTTP", st, json.dumps(r)[:1500] if r else "")
    elif cmd == "billing":
        q = {"bucketSize": "day"}
        if len(sys.argv) > 2:
            q["podId"] = sys.argv[2]
        st, r = call("GET", "/billing/pods", query=q)
        out("HTTP", st, json.dumps(r)[:4000])
    else:
        sys.exit(__doc__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
