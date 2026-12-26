"""One optional region file shared by Lean processes with the same trusted package cache."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import struct
from tempfile import TemporaryDirectory
import time

from from_cache import paths, pins
import kernel
import native

BASE = Path.home() / ".leansprint" / "regions"
ALIGN = 65536
MAGIC = b"LFREG01\0"
VARIABLE = "LEANSPRINT_REGION_FILE"
TABLES = "LEANSPRINT_TABLES"


def location(root, cache):
    source = [native.REV, str(root.resolve()), str(cache.resolve()), pins(cache)]
    return BASE / native.digest(MAGIC + json.dumps(source, sort_keys=True).encode())[:24]


def enabled(root, cache, env):
    """Use only an intact, locally published pack. Lean checks original file stamps on open."""
    env.pop(VARIABLE, None)
    env.pop(TABLES, None)
    if not cache or not kernel.active():
        return False
    folder = location(root, cache)
    marker = folder / "ready.json"
    if not marker.exists():
        return False
    record = json.loads(marker.read_text("utf-8"))
    path = folder / "packages.lfr"
    st = path.stat()
    if path.is_symlink() or (record["size"], record["mtime_ns"]) != (st.st_size, st.st_mtime_ns):
        raise ValueError("Region file changed. Rebuild it with pack.")
    env[VARIABLE] = str(path)
    return True


@contextmanager
def share(env, snapshot, folder):
    """Pin one verified package snapshot for the lifetime of a cold Windows build."""
    import _winapi
    path = Path(env[VARIABLE])
    # FILE_SHARE_READ. A new pack can be installed only after the last reader exits.
    handle = _winapi.CreateFile(str(path), _winapi.GENERIC_READ, 1, 0, _winapi.OPEN_EXISTING, 0, 0)
    try:
        record = json.loads(path.with_name("ready.json").read_text("utf-8"))
        if record["snapshot"] == snapshot:
            if path.is_symlink() or native.artifact(path) != {
                    k: record[k] for k in ("size", "mtime_ns", "sha256")}:
                raise ValueError("Package snapshot changed during validation")
            folder.mkdir()
            env[TABLES] = str(folder)
        yield
    finally:
        env.pop(TABLES, None)
        _winapi.CloseHandle(handle)


def inputs(directory):
    from graph import PARTS
    with os.scandir(directory) as it:
        entries = sorted(it, key=lambda e: e.name)
    for e in entries:
        if e.is_dir(follow_symlinks=False):
            yield from inputs(e.path)
        elif e.is_file(follow_symlinks=False) and e.name.endswith(PARTS):
            yield e


def load(e):
    st = e.stat()
    data = Path(e.path).read_bytes()
    if (len(data) <= 88 or data[:6] != b"olean\x02" or data[40:80] != native.REV.encode()
            or len(data) != st.st_size):
        raise ValueError(f"Unexpected Lean region: {e.path}")
    return e.path.encode("utf-8"), st.st_mtime_ns // 100 + 116444736000000000, data


def write(roots, path):
    """Store complete, unmodified Lean files at Windows mapping boundaries."""
    table, count = bytearray(), 0
    with path.open("wb") as out, ThreadPoolExecutor(max_workers=6) as pool:
        out.write(bytes(ALIGN))
        for root in roots:
            files = list(inputs(root))
            for start in range(0, len(files), 32):
                for name, stamp, data in pool.map(load, files[start:start+32]):
                    offset = out.tell()
                    table += struct.pack("<IQQQ", len(name), offset, len(data), stamp)
                    table += data[:88] + name
                    out.write(data)
                    out.write(bytes((-len(data)) % ALIGN))
                    count += 1
        position = out.tell()
        out.write(table)
        out.seek(0)
        out.write(struct.pack("<8sQQQ", MAGIC, count, position, len(table)))
    return count


def prepare(cache):
    from graph import dependency_stamp
    start = time.perf_counter()
    exe, dirs = paths(Path.cwd(), cache)
    root = native.prefix(exe)
    if kernel.active() is None:
        raise ValueError("Build the private Windows compiler with scripts/kernel.py first")
    folder = location(root, cache)
    folder.mkdir(exist_ok=True, parents=True)
    # Never include project output or source files.
    roots = [dirs[0], *dirs[2:]]
    snapshot = dependency_stamp(roots)
    path = folder / "packages.lfr"
    marker = folder / "ready.json"
    if marker.exists():
        old = json.loads(marker.read_text("utf-8"))
        if (old["snapshot"] == snapshot and path.is_file() and not path.is_symlink()
                and native.file_digest(path) == old["sha256"] and path.stat().st_mtime_ns == old["mtime_ns"]):
            return dict(old, reused=True)
    with TemporaryDirectory(dir=folder) as tmp:
        staging = Path(tmp) / path.name
        count = write(roots, staging)
        record = dict(files=count, snapshot=snapshot, **native.artifact(staging))
        if dependency_stamp(roots) != snapshot:
            raise ValueError("Package cache changed during preparation")
        record["seconds"] = round(time.perf_counter() - start, 3)
        status = Path(tmp) / marker.name
        status.write_text(json.dumps(record), "utf-8")
        staging.replace(path)
        status.replace(marker)
    return dict(record, reused=False)
