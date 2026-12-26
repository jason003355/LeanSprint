"""Link a pinned, trusted Lake cache's generated tactic C into a private worker."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import sys
import time

import native
from from_cache import paths, pins

ROOTS = ("Ring", "FieldSimp", "Linarith", "Positivity", "NormNum", "FunProp", "GCongr", "Push")
FLAGS = ("-O1", "-w", "-c")


def location(cache):
    key = [native.location().name, native.file_digest(Path(__file__)), str(cache.resolve())]
    return Path.home() / ".leansprint/tactics" / native.digest(json.dumps(key).encode())[:20]


def graph(libs):
    """Read the compiler's import list. Reject missing or ambiguous generated units."""
    files = {}
    pending = ["Mathlib.Tactic." + name for name in ROOTS]
    while pending:
        mod = pending.pop()
        if mod in files or mod.split(".")[0] in ("Lean", "Init", "Std", "Lake"):
            continue
        if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", mod):
            raise ValueError(f"Unsupported module {mod}")
        rel = mod.replace(".", "/")
        matches = [lib for lib in libs if (lib / (rel + ".olean")).is_file()]
        if len(matches) != 1:
            raise ValueError(f"Expected one built library for {mod}")
        c = matches[0].parents[1] / "ir" / (rel + ".c")
        with c.open(encoding="utf-8") as f:
            if f.readline().strip() != "// Lean compiler output" or f.readline().strip() != "// Module: " + mod:
                raise ValueError(f"Unexpected generated C for {mod}")
            imports = f.readline()
            if not imports.startswith("// Imports:"):
                raise ValueError(f"Missing generated imports for {mod}")
        pending.extend(re.findall(r"\bimport (?:all )?(\S+)", imports))
        files[mod] = (c, matches[0] / rel)
    return files


def fingerprint(files):
    # The cache is immutable for a session, just like a prepared import image.
    rows = []
    for mod, (c, base) in sorted(files.items()):
        for p in (c, *(base.with_suffix(ext) for ext in
                      (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"))):
            try:
                st = p.stat()
                rows.append((str(p), st.st_size, st.st_mtime_ns))
            except FileNotFoundError:
                if p == c or p.suffix == ".olean":
                    raise
    return native.digest(json.dumps(rows).encode())


def manifest(cache, libs, files, before):
    if fingerprint(files) != before:
        raise ValueError("Cache changed during compilation")
    return dict(inputs=before, modules=len(files), pins=pins(cache), libs=list(map(str, libs)),
                owners={mod: libs.index(base.parents[len(mod.split("."))-1])
                        for mod, (_, base) in files.items()})


def restore_archive(stored, dest):
    """Verify the actual copy that will be linked. Only use trusted local caches."""
    stamp = stored.with_suffix(".sha256")
    if not stamp.is_file() or not stored.is_file():
        return False
    expected = stamp.read_bytes()
    shutil.copyfile(stored, dest)
    if native.file_digest(dest).encode("ascii") == expected:
        return True
    dest.unlink()
    return False


def keep_archive(source, stored):
    """Publish last, once the compiler inputs have been rechecked."""
    stored.parent.mkdir(exist_ok=True, parents=True)
    temp = source.with_suffix(".copy")
    stamp = source.with_suffix(".sha256")
    shutil.copyfile(source, temp)
    stamp.write_text(native.file_digest(source), "ascii")
    temp.replace(stored)
    stamp.replace(stored.with_suffix(".sha256"))


def build(cache):
    exe, dirs = paths(Path.cwd(), cache)
    root = native.prefix(exe)
    files = graph(dirs[2:])
    before = fingerprint(files)
    target = location(cache)
    target.parent.mkdir(parents=True, exist_ok=True)
    current = manifest(cache, dirs[2:], files, before)
    if (target / "build.json").is_file():
        try:
            record = json.loads((target / "build.json").read_text("utf-8"))
            if isinstance(record, dict) and record.get("tactics") == json.loads(json.dumps(current)):
                native.installed(root, target)
                if native.kernel.active():
                    native.compiler(root, target)
                return dict(record, reused="worker")
        except (OSError, ValueError, KeyError, TypeError):
            pass

    # A worker or kernel upgrade changes the executable. It need not change
    # a single object compiled from Mathlib. Keep this archive independently.
    key = [native.REV, str(root), FLAGS, before, *(
        native.file_digest(root / "bin" / tool) for tool in ("leanc.exe", "clang.exe", "llvm-ar.exe"))]
    stored = target.parent / "objects" / (native.digest(json.dumps(key).encode()) + ".a")
    reused = False

    def archive(work, run):
        nonlocal reused
        bundle = work / "tactics.a"
        reused = restore_archive(stored, bundle)

        def compile_one(mod):
            run("leanc", *FLAGS, files[mod][0], "-o", mod + ".o")

        if not reused:
            order = sorted(files, key=lambda n: -files[n][0].stat().st_size)
            with ThreadPoolExecutor(max_workers=6) as pool:
                list(pool.map(compile_one, order))
            (work / "objects.rsp").write_text("\n".join(n + ".o" for n in sorted(files)), "utf-8")
            run("llvm-ar", "rcs", "tactics.a", "@objects.rsp")
        if paths(Path.cwd(), cache)[1] != dirs:
            raise ValueError("Cache changed during compilation")
        info = manifest(cache, dirs[2:], files, before)
        if not reused:
            keep_archive(bundle, stored)
        return info

    record = native.compile_worker(root, target, archive)
    return dict(record, reused="archive" if reused else "none")


def installed(root, cache, lib, *, driver=False):
    target = location(cache)
    worker = native.installed(root, target, driver=driver)
    data = json.loads((target / "build.json").read_text("utf-8"))["tactics"]
    dirs = list(map(Path, os.environ["LEAN_PATH"].split(os.pathsep)))
    # from_cache has just checked the dependency revisions. Reuse the saved
    # closure, avoiding thousands of path searches and C parses at startup.
    expected = [root / "lib/lean", lib, *map(Path, data["libs"])]
    if (dirs != expected or pins(Path.cwd()) != pins(cache) or
            data["pins"] != json.loads(json.dumps(pins(cache)))):
        raise ValueError("Native tactics require the pinned dependency path")
    files = {}
    checked = set()
    for mod, idx in data["owners"].items():
        name = mod.split(".")[0]
        if (name, idx) not in checked:
            for other in dirs[:idx+2]:
                if (other / name).exists() or (other / (name + ".olean")).exists():
                    raise ValueError(f"Earlier library shadows {name}")
            checked.add((name, idx))
        owner = dirs[2+idx]
        rel = mod.replace(".", "/")
        files[mod] = (owner.parents[1] / "ir" / (rel + ".c"), owner / rel)
    if data["inputs"] != fingerprint(files):
        raise ValueError("Native tactic inputs changed. Rebuild with tactics.py")
    return worker


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Run python tactics.py TRUSTED_CACHE_PROJECT in a matching project")
    cache = Path(sys.argv[1]).resolve()
    start = time.perf_counter()
    info = build(cache)
    print(json.dumps(dict(worker=str(location(cache)), modules=info["tactics"]["modules"], reused=info["reused"],
                          seconds=round(time.perf_counter()-start, 3), sha256=info["sha256"])))
