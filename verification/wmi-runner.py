#!/usr/bin/env python3
"""Bounded, source-locked Palomar preflight, only on a WMI compute node."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import socket
import subprocess
import tarfile
import time

HERE = Path(__file__).resolve().parent
RUN = HERE.parent / "run"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    assert os.environ.get("SLURM_JOB_ID") and not socket.gethostname().startswith("access")
    manifest_path = HERE / "MANIFEST.json"
    assert digest(manifest_path) == HERE.parent.name
    manifest = json.loads(manifest_path.read_text())
    for name, row in manifest.items():
        assert digest(HERE / name) == row["sha256"], name
    assert not RUN.exists()
    RUN.mkdir()
    shutil.copytree(HERE / "project", RUN / "project")
    project = RUN / "project"
    logs = RUN / "logs"
    logs.mkdir()
    commands = []
    result = {"status": "running", "job_id": os.environ["SLURM_JOB_ID"],
              "hostname": socket.gethostname(), "input_sha256": HERE.parent.name,
              "started_utc": datetime.now(timezone.utc).isoformat(), "lean_local": False}

    def run(label, argv, expected_success=True, timeout=300, cwd=project):
        start = time.monotonic()
        with (logs / f"{label}.stdout").open("w") as out, (logs / f"{label}.stderr").open("w") as err:
            p = subprocess.run(argv, cwd=cwd, stdout=out, stderr=err, timeout=timeout)
        row = {"label": label, "argv": argv, "cwd": str(cwd), "returncode": p.returncode,
               "expected_success": expected_success, "wall_seconds": time.monotonic() - start}
        commands.append(row)
        with (RUN / "commands.jsonl").open("a") as stream:
            stream.write(json.dumps(row) + "\n")
        print(json.dumps(row), flush=True)
        assert (p.returncode == 0) == expected_success, row
        return (logs / f"{label}.stdout").read_text() + (logs / f"{label}.stderr").read_text()

    try:
        version = run("version", ["lean", "--version"])
        assert "4.35.0-rc3" in version
        prefix = Path(run("prefix", ["lean", "--print-prefix"]).strip())
        result["tool_sha256"] = {name: digest(prefix / "bin" / name) for name in
            ["lean", "lake", "leanexport", "leanchecker", "nanoda_bin", "con-ron"]}
        # Rootless build of Palomar's exact upstream bubblewrap release.
        # libcap's matching development header is local to this job; linking
        # uses the system libcap.so.2. No system package or privilege changes.
        toolsrc = RUN / "toolsrc"
        toolsrc.mkdir()
        sources = json.loads((HERE / "vendor/sources.json").read_text())
        for name, row in sources.items():
            archive = HERE / "vendor" / name
            assert digest(archive) == row["sha256"], name
            with tarfile.open(archive) as tf:
                for member in tf.getmembers():
                    path = Path(member.name)
                    assert not path.is_absolute() and ".." not in path.parts
                tf.extractall(toolsrc)
        bsrc = toolsrc / "bubblewrap-0.12.0"
        (bsrc / "config.h").write_text('#define PACKAGE_STRING "bubblewrap 0.12.0"\n')
        bwrap = toolsrc / "bwrap"
        run("build-bwrap", ["gcc", "-O2", "-D_GNU_SOURCE", "-Werror=implicit-function-declaration",
            "-I", str(bsrc), "-I", str(toolsrc / "libcap-2.44/libcap/include"),
            "bubblewrap.c", "bind-mount.c", "network.c", "utils.c", "chroot_realpath.c", "safe_openat.c",
            "-Wl,-l:libcap.so.2", "-o", str(bwrap)], cwd=bsrc)
        os.environ["COMPARATOR_BWRAP"] = str(bwrap)
        result["sandbox_sources"] = sources
        result["bwrap_sha256"] = digest(bwrap)
        result["bwrap_version"] = run("bwrap-version", [str(bwrap), "--version"]).strip()
        assert result["bwrap_version"] == "bubblewrap 0.12.0"
        run("bwrap-smoke", [str(bwrap), "--ro-bind", "/", "/", "--unshare-all",
                             "--die-with-parent", "--", "/bin/true"])
        run("build", ["lake", "build"], timeout=600)
        workbook = run("workbook", ["lake", "env", "lean", "WorkbookAudit.lean"])
        assert "Axiom allowlist passed" in workbook
        run("challenge-imports", ["lake", "env", "lean", "--deps-json", "Challenge.lean"])
        config = json.loads((project / "comparator.json").read_text())
        config["external_kernels"] = {
            "nanoda": [str(prefix / "bin/nanoda_bin")],
            "con-ron": [str(prefix / "bin/con-ron"), "--jobs=2"],
        }
        protected = RUN / "protected-comparator.json"
        protected.write_text(json.dumps(config, indent=2) + "\n")
        comparator = run("comparator", ["lake", "comparator", "--config", str(protected)], timeout=600)
        assert "Your solution is okay!" in comparator
        result["compared_theorems"] = config["theorem_names"]
        result["external_kernels"] = config["external_kernels"]
        helper = run("published-helper", ["python3", "scripts/verify_comparator.py"], timeout=600)
        assert "Your solution is okay!" in helper
        result["published_helper"] = "passed"
        # Exercise the ported module-aware audit against an actual extra axiom.
        # The fixture is outside the submitted project and never imported by it.
        negative = RUN / "AuditNegative.lean"
        imports = (project / "WorkbookAudit.lean").read_text().split("#audit_bruck_axioms", 1)[0]
        negative.write_text(imports + "\npublic axiom Bruck.unexpectedPalomarAuditAxiom : False\n#audit_bruck_axioms\n")
        rejected = run("negative-axiom", ["lake", "env", "lean", str(negative)], expected_success=False)
        assert "Project axiom declaration: Bruck.unexpectedPalomarAuditAxiom" in rejected
        result["negative_axiom_regression"] = "rejected as expected"
        for name, row in manifest.items():
            if name.startswith("project/"):
                assert digest(RUN / name) == row["sha256"], name
        result["status"] = "passed"
    except BaseException as exc:
        result.update(status="failed", error=repr(exc))
        raise
    finally:
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        result.update(finished_utc=datetime.now(timezone.utc).isoformat(), commands=len(commands),
                      cpu_seconds=usage.ru_utime + usage.ru_stime, maxrss_kib=usage.ru_maxrss)
        (RUN / "completion.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
