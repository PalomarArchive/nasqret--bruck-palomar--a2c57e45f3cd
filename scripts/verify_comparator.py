#!/usr/bin/env python3
"""Run the pinned, sandboxed Comparator and independent kernels on WMI."""
import json
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
if sys.platform != "linux" or not os.environ.get("SLURM_JOB_ID") or socket.gethostname().startswith("access"):
    raise SystemExit("Run this script inside a WMI SLURM compute allocation, not locally or on the gateway.")
toolchain = (root / "lean-toolchain").read_text().strip()
version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=root, text=True)
if toolchain.removeprefix("leanprover/lean4:v") not in version:
    raise SystemExit("Active Lean does not match lean-toolchain")
prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=root, text=True).strip())
bwrap = shutil.which(os.environ.get("COMPARATOR_BWRAP", "bwrap"))
if not bwrap:
    raise SystemExit("Install bubblewrap >= 0.12.0 or set COMPARATOR_BWRAP to its genuine executable.")
bversion = subprocess.check_output([bwrap, "--version"], text=True).strip()
match = re.search(r"bubblewrap (\d+)\.(\d+)\.(\d+)", bversion)
if not match or tuple(map(int, match.groups())) < (0, 12, 0):
    raise SystemExit(f"Unsupported sandbox version: {bversion}")
os.environ["COMPARATOR_BWRAP"] = bwrap
config = json.loads((root / "comparator.json").read_text())
if "external_kernels" in config:
    raise SystemExit("Submitted comparator.json must leave kernel selection to Palomar")
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [str(prefix / "bin/nanoda_bin")],
    "con-ron": [str(prefix / "bin/con-ron"), "--jobs=2"],
}
with tempfile.TemporaryDirectory(prefix="bruck-comparator-") as temporary:
    path = Path(temporary) / "config.json"
    path.write_text(json.dumps(config, indent=2) + "\n")
    subprocess.run(["lake", "comparator", "--config", str(path)], cwd=root, check=True)
