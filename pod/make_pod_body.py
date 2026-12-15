#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Write the Runpod v2 create-pod body.

Safety nets (no API key ever enters the pod):
  1. The container's main process is a deadline loop. When the deadline in /deadline passes
     (or setup fails), the process exits, and restarts={NEVER, terminateOnExit} makes Runpod
     terminate (delete) the pod. The deadline can be extended over SSH by rewriting /deadline.
  2. stopAt: a hard stop at create time + STOP_HOURS, which ends GPU billing even if (1) fails.
  3. A local watchdog (pod/watchdog.sh) terminates the pod through the API after its own deadline.
Usage: make_pod_body.py PUBKEY_FILE DEADLINE_HOURS STOP_HOURS OUT.json [NAME]
"""
import datetime as dt
import json
import sys

pub, dl_h, stop_h, out = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
name = sys.argv[5] if len(sys.argv) > 5 else "gpu-sweep"
startup = (
    "set -e; "
    "echo $(( $(date +%s) + " + str(int(dl_h * 3600)) + " )) > /deadline; "
    "apt-get update -qq; "
    "DEBIAN_FRONTEND=noninteractive apt-get install -y -qq openssh-server zstd > /dev/null; "
    "mkdir -p /root/.ssh /run/sshd; "
    "echo \"$PUBLIC_KEY\" > /root/.ssh/authorized_keys; "
    "chmod 700 /root/.ssh; chmod 600 /root/.ssh/authorized_keys; "
    "/usr/sbin/sshd; "
    "echo setup-ok; "
    "while [ \"$(date +%s)\" -lt \"$(cat /deadline)\" ]; do sleep 20; done; "
    "echo deadline-reached-exiting"
)
stop_at = (dt.datetime.now(dt.timezone.utc) + dt.timedelta(hours=stop_h)).replace(microsecond=0)
body = {
    "name": name,
    "image": "nvidia/cuda:12.4.1-devel-ubuntu22.04",
    "cloud": "COMMUNITY",
    "gpu": {"id": "NVIDIA GeForce RTX 4090", "count": 1, "minCudaVersion": "12.4"},
    "disk": 30,
    "ports": ["22/tcp"],
    "env": {"PUBLIC_KEY": open(pub).read().strip()},
    "entrypoint": ["/bin/bash", "-c"],
    "cmd": [startup],
    "stopAt": stop_at.isoformat().replace("+00:00", "Z"),
    "restarts": {"policy": "NEVER", "terminateOnExit": True},
}
import os
if os.environ.get("MIN_VCPU"):  # placement filter: host vCPUs per GPU
    body["gpu"]["minVcpuCountPerGpu"] = int(os.environ["MIN_VCPU"])
json.dump(body, open(out, "w"), indent=1)
print("stopAt", body["stopAt"])
