"""Compile the optional replay helper with the stock Lean toolchain and libraries."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

import native

SOURCE = Path(__file__).with_name("ProjectReplay.lean").resolve()
BASE = Path.home() / ".leansprint" / "checkers"


def location(root):
    key = native.digest(b"\0".join((str(root).encode(), native.REV.encode(),
                                    SOURCE.read_bytes(), Path(__file__).read_bytes())))
    return BASE / key[:24]


def command(lean):
    """Runs with upstream Lean on all platforms. Refuse a damaged native helper."""
    root = lean.resolve().parents[1]
    dest = location(root)
    if os.name != "nt" or not dest.exists():
        return [lean, "-j4", "-DwarningAsError=true", "--run", SOURCE]
    exe = dest / "replay.exe"
    marker = json.loads((dest / "build.json").read_text("utf-8"))
    if (native.prefix(lean) != root or marker.get("root") != str(root)
            or marker.get("revision") != native.REV or marker.get("source") != native.file_digest(SOURCE)
            or native.artifact(exe) != marker.get("output")):
        raise ValueError("Invalid upstream replay executable")
    return [exe]


def build(lean):
    root = native.prefix(lean)
    dest = location(root)
    exe = root / "bin/lean.exe"
    if not dest.exists():
        dest.parent.mkdir(exist_ok=True, parents=True)
        env = dict(os.environ, LEAN_SYSROOT=str(root), LEAN_PATH=str(root / "lib/lean"))
        env.pop("LEAN_CC", None)
        with TemporaryDirectory(dir=dest.parent) as folder:
            work = Path(folder)
            shutil.copyfile(SOURCE, work / SOURCE.name)
            result = work / "result"
            result.mkdir()
            # Intentionally link no LeanSprint compiler objects, plugins or local libraries.
            for cmd in ([exe, "-j4", "-DwarningAsError=true", "-c", "replay.c", SOURCE.name],
                        [root / "bin/leanc.exe", "-O3", "replay.c", "-o", result / "replay.exe"]):
                sp.run(cmd, cwd=work, env=env, check=True, timeout=300)
            if dest != location(root) or native.file_digest(work / SOURCE.name) != native.file_digest(SOURCE):
                raise ValueError("Replay helper changed during compilation")
            record = dict(root=str(root), revision=native.REV, source=native.file_digest(SOURCE),
                          output=native.artifact(result / "replay.exe"))
            (result / "build.json").write_text(json.dumps(record), "utf-8")
            result.rename(dest)
    return command(exe)[0]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Official Lean 4.36.0")
    print(build(parser.parse_args().lean))
