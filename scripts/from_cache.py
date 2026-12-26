#!/usr/bin/env python3
"""Use an existing dependency cache for preflight in a clean project with matching pins."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory
from batch import Batch, name, stamp


def pins(root):
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8-sig"))
    result = {}
    for pkg in manifest["packages"]:
        key = pkg["name"]
        if pkg["type"] != "git" or pkg.get("subDir") or not key.isidentifier():
            raise ValueError(f"Use the regular project environment for {key}")
        result[key] = (pkg["url"], pkg["rev"])
    return result


def paths(project, prepared):
    def version(root):
        return (root / "lean-toolchain").read_text(encoding="utf-8-sig").strip()
    if version(project) != version(prepared):
        raise ValueError("Toolchain pins differ")
    expected = pins(project)
    if pins(prepared) != expected:
        raise ValueError("Locked dependency graphs differ")
    prefix = Path(sp.check_output(["lean", "--print-prefix"], cwd=project, text=True).strip())
    dirs = [prefix / "lib/lean", project / ".lake/build/lib/lean"]
    def checked_package(item):
        key, (_, rev) = item
        package = prepared / ".lake/packages" / key
        actual = sp.check_output(["git", "-C", str(package), "rev-parse", "HEAD"], text=True).strip()
        if actual != rev:
            raise ValueError(f"Wrong dependency revision in {package}")
        lib = package / ".lake/build/lib/lean"
        return lib if lib.is_dir() else None
    if expected:
        with ThreadPoolExecutor(max_workers=4) as pool:
            dirs.extend(p for p in pool.map(checked_package, expected.items()) if p is not None)
    return prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean"), dirs


def fingerprint(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_files(folder, files, *, check_stamps=False):
    """Hash each file in full. Use a bounded queue even on very large projects."""
    def check(row):
        relative, expected = row
        path = folder / relative
        before = stamp(path) if check_stamps else True
        if fingerprint(path) != expected or (check_stamps and before != stamp(path)):
            return None
        return before
    if len(files) < 64:
        return dict(zip(files, map(check, files.items())))
    items = list(files.items())
    def shard(start):
        return [(row[0], check(row)) for row in items[start::6]]
    with ThreadPoolExecutor(max_workers=6) as pool:
        return dict(row for chunk in pool.map(shard, range(6)) for row in chunk)


def library(project, dirs, *, compiled=False):
    identity = [str(project.resolve()), *map(str, dirs)]
    for filename in ("lean-toolchain", "lake-manifest.json", "lakefile.lean", "lakefile.toml"):
        filename = project / filename
        identity.append(fingerprint(filename) if filename.exists() else None)
    key = hashlib.sha256(json.dumps(identity).encode()).hexdigest()[:24]
    return Path.home() / ".leansprint" / ("compiled" if compiled else "libraries") / key


def active(project, dest, verified=None, *, provisional=False):
    """Only the source planner can consume a partially dirty private library.

    A direct invocation has no dependency planner and needs a clean tree.
    The broker instead records exactly which source stamps matched at startup.
    """
    try:
        record = json.loads((dest / "inputs.json").read_text("utf-8"))
        if bool(record.get("provisional")) != provisional:
            return False
        if "external" in record:
            from graph import dependency_stamp
            if record["external"] != dependency_stamp(list(map(Path, record["roots"]))):
                return False
        sources = verify_files(project, record["inputs"], check_stamps=True)
        if verified is None and None in sources.values():
            return False
        if None in verify_files(dest, record["outputs"]).values():
            return False
        if verified is not None:
            verified.update({Path(k): s for k, s in sources.items()})
        return True
    except (OSError, ValueError, KeyError):
        return False


def compile_imports(project, exe, dirs, module):
    """Use official Lean on the local prerequisites of a clean, single-root checkout."""
    from engine import addresses
    if addresses()[1].exists() or dirs[1].exists():
        raise ValueError("Compile imports in an idle clean checkout only")
    dest = library(project, dirs)
    dest.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=dest.parent) as tmp:
        lib = Path(tmp) / "lib"
        lib.mkdir()
        batch = Batch(project, lib, [name(module)])
        inputs = {}
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [dirs[0], lib, *dirs[2:]])))
        for key in batch.order:
            if key == module:
                continue
            source = Path(key.replace(".", "/") + ".lean")
            out = lib / source.with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            inputs[str(source)] = fingerprint(project / source)
            sp.run([exe, "-j4", "-DwarningAsError=true", source, "-o", out],
                   cwd=project, env=env, check=True, timeout=900)
        if (not inputs or batch.configuration() != batch.config or
                any(stamp(p) != value for p, value in batch.sources.items())):
            raise ValueError("No local prerequisites, or sources changed during compilation")
        outputs = {str(p.relative_to(lib)): fingerprint(p) for p in lib.rglob("*") if p.is_file()}
        (lib / "inputs.json").write_text(json.dumps(dict(inputs=inputs, outputs=outputs)), "utf-8")
        if not active(project, lib):
            raise ValueError("Local dependencies changed")
        if dest.exists():
            if not (dest / "inputs.json").is_file() or dest.is_symlink():
                raise ValueError("Unexpected library directory")
            dest.replace(Path(tmp) / "superseded")
        try:
            lib.replace(dest)
        except OSError:
            if (Path(tmp) / "superseded").exists():
                (Path(tmp) / "superseded").replace(dest)
            raise
    print(json.dumps(dict(library=str(dest), modules=len(inputs))))


def environment(cache, *, verified=None):
    exe, dirs = paths(Path.cwd(), cache)
    if not dirs[1].exists():
        for compiled in (True, False):
            saved = library(Path.cwd(), dirs, compiled=compiled)
            if active(Path.cwd(), saved, verified):
                dirs[1] = saved
                break
    return exe, dirs[1], os.pathsep.join(map(str, dirs))
