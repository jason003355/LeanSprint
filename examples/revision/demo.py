"""Rehearse a paper revision in an isolated checkout using just Python and stock Lean."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
CLI = HERE.parents[1] / "scripts/lean_batch.py"


def demo():
    start = time.monotonic()
    prefix = Path(sp.check_output(["lean", "--print-prefix"], cwd=HERE / "draft", text=True).strip())
    with TemporaryDirectory(prefix="sprint-") as folder:
        tmp = Path(folder)
        tree = tmp / "draft"
        shutil.copytree(HERE / "draft", tree, ignore=shutil.ignore_patterns(".lake"))
        env = dict(os.environ, HOME=folder, USERPROFILE=folder,
                   ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")),
                   PATH=str(prefix / "bin")+os.pathsep+os.environ["PATH"])
        print("1/3  Read two written proofs and locate the Lean claims.", flush=True)
        def run(*args):
            p = sp.run([sys.executable, "-B", CLI, *args], cwd=tree, env=env,
                       stdout=sp.PIPE, encoding="utf-8", timeout=600)
            if p.returncode:
                raise RuntimeError(p.stdout[-2000:] or f"{args[0]} failed")
            return json.loads(p.stdout)
        index = run("paper", HERE / "paper.tex", "--links", tree / "links.md", "--out", tmp / "paper.json")
        if (index["labels"], index["proofs"], index["bindings"]) != (2, 2, 2) or index["notes"]:
            raise ValueError("Incomplete paper index")
        print("2/3  Repair the induction after head_step was renamed to amounts_cons.", flush=True)
        out = tmp / "checked"
        result = run("port", "Ledger", "--cache", ".", "--portable", "--from", HERE / "old",
                     "--budget", "30000", "--out", out)
        if (not result["ok"] or result["scope"] != "official_project_axioms"
                or result["transferred"] != 2 or result["remaining"] or result["audit"]["violations"]):
            raise ValueError(f"Unexpected audit: {result}")
        final = out / "project"
        text = (final / "Ledger/Amounts.lean").read_text("utf-8")
        if "rw [amounts_cons, ih]" not in text or any(
                "sorry" in f.read_text("utf-8") for f in final.rglob("*.lean")):
            raise ValueError("The repaired sources did not match the intended proof")
        print("3/3  Verify the assembled project with lake --wfail build.", flush=True)
        sp.run(["lake", "--wfail", "build"], env=env, cwd=final, check=True, timeout=600)
        print(f"Passed in {time.monotonic()-start:.1f}s. 2 proofs reused, 0 holes, 0 axiom violations.")


if __name__ == "__main__":
    demo()
