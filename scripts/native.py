"""Build the standalone LeanSprint worker with the pinned Windows Lean toolchain."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess as sp
import tempfile
import time

import kernel

HERE = Path(__file__).resolve().parent
REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
IR_SHA256 = "5b0a5b2c3a56e63ac03998bd286a29c8ac3e6520fe3caacb6e534e0567dacdac"
EXPORT_SHA256 = "21df8ee00f6a52d34661f0b6dedc9910fac312de566fb25dee870ad196bc2662"
SOURCES = ("Bridge.lean", "registry.c", "native.py")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def prefix(lean):
    if os.name != "nt":
        raise ValueError("The indexed worker requires Windows x64 Lean 4.36.0")
    def query(cmd, opt):
        return sp.check_output([cmd, opt], encoding="utf-8", timeout=20).strip()
    root = Path(query(lean, "--print-prefix")).resolve()
    if query(root / "bin/lean.exe", "--githash") != REV:
        raise ValueError("Indexed worker requires official Windows Lean 4.36.0")
    return root


def location():
    inputs = [(HERE / name).read_bytes() for name in SOURCES]
    if pack := kernel.active():
        inputs.extend([pack.name.encode(), (pack / "build.json").read_bytes()])
    key = digest(b"\0".join(inputs))[:20]
    # Store Python may redirect LocalAppData away from native subprocesses.
    return Path.home() / ".leansprint" / "workers" / key


def installed(root, directory=None, *, driver=False):
    directory = directory or location()
    worker = directory / ("lean-fast.exe" if driver else "leansprint.exe")
    try:
        record = json.loads((directory / "build.json").read_text("utf-8"))
        stamp = record["compiler"] if driver else record
        pack = kernel.active()
        st = worker.stat()
        if (record["revision"] == REV and Path(record["root"]) == root and
                record.get("kernel") == (pack.name if pack else None) and
                stamp["size"] == st.st_size and stamp["mtime_ns"] == st.st_mtime_ns and
                file_digest(worker) == stamp["sha256"]):
            return worker
    except (OSError, KeyError, ValueError):
        pass
    if driver:
        raise ValueError("Missing or stale private compiler. Rebuild the kernel and any native tactics.")
    raise ValueError(f"Missing or stale worker. Run python \"{HERE / 'native.py'}\" in the pinned project")


def compiler(root, directory=None):
    return installed(root, directory, driver=True)


def artifact(exe):
    st = exe.stat()
    return dict(size=st.st_size, mtime_ns=st.st_mtime_ns, sha256=file_digest(exe))


def bind_interpreter(obj):
    """Bind two undefined COFF symbols in the interpreter link input only.

    This is the equivalent of objcopy --redefine-sym on a single archive member.
    Only the external symbol names change. All .text and relocations are preserved.
    Never touch the archive, other objects, DLLs or any running process.
    """
    if digest(obj) != IR_SHA256:
        raise ValueError("Unsupported Lean interpreter object")
    machine, _, _, table, count, _, _ = struct.unpack_from("<HHLLLHH", obj)
    strings = table + 18 * count
    if machine != 0x8664 or strings + struct.unpack_from("<I", obj, strings)[0] != len(obj):
        raise ValueError("Unexpected COFF layout")
    bindings = {b"K32EnumProcessModules": b"lf_providers",
                b"__imp_GetProcAddress": b"lf_lookup_slot"}
    out = bytearray(obj)
    i = 0
    while i < count:
        pos = table + 18 * i
        zero, offset, value, section, _, storage, aux = struct.unpack_from("<LLLhHBB", obj, pos)
        if zero == value == section == 0 and storage == 2:
            name = obj[strings + offset:obj.index(b"\0", strings + offset)]
            if name in bindings:
                struct.pack_into("<I", out, pos + 4, len(out) - strings)
                out.extend(bindings.pop(name) + b"\0")
        i += 1 + aux
    if bindings:
        raise ValueError("Unexpected Lean interpreter imports")
    struct.pack_into("<I", out, strings, len(out) - strings)
    return bytes(out)


def symbols(archive):
    """Read the GNU archive's big-endian symbol index, without loading object code."""
    with archive.open("rb") as f:
        if f.read(8) != b"!<arch>\n" or f.read(16).strip() != b"/":
            raise ValueError(f"Unexpected library format in {archive}")
        f.seek(56)
        size = int(f.read(10))
        if f.read(2) != b'\x60\n':
            raise ValueError("Bad archive header")
        block = f.read(size)
    count = int.from_bytes(block[:4], "big")
    names = block[4 + 4 * count:].split(b"\0")[:count]
    if len(names) != count:
        raise ValueError(f"Incomplete symbol index in {archive}")
    return set(names)


def exports(lib):
    def collect(parts):
        return set().union(*(symbols(lib / ("lib" + part + ".a")) for part in parts))
    static = collect(("Lean", "Init", "Std", "leancpp", "leanrt"))
    imports = collect(("leanshared.dll", "leanshared_1.dll", "leanshared_2.dll", "Init_shared.dll"))
    # In Windows import libraries data may have only an __imp_ entry.
    names = {s.removeprefix(b"__imp_") for s in imports}
    selected = sorted(s for s in names & static
                      if not s.startswith(b"_Z") and re.fullmatch(rb"[A-Za-z_][A-Za-z_0-9]*", s))
    if digest(b"\0".join(selected)) != EXPORT_SHA256:
        raise ValueError("Unexpected official Lean export set")
    return selected


def registry(names, path):
    # Each entry uses a byte offset for its exact name and a linker-resolved address.
    with path.open("wb") as out:
        out.write(b'.section .rdata,"dr"\n.globl lf_names\nlf_names:\n')
        for name in names:
            out.write(b'.asciz "' + name + b'"\n')
        out.write(b'.balign 4\n.globl lf_count\nlf_count: .long %d\n' % len(names))
        out.write(b'.globl lf_offsets\nlf_offsets:\n')
        offset = 0
        for name in names:
            out.write(b'.long %d\n' % offset)
            offset += len(name) + 1
        out.write(b'.balign 8\n.globl lf_values\nlf_values:\n')
        for name in names:
            out.write(b'.quad ' + name + b'\n')


def compile_worker(root, target, extension=None):
    lib = root / "lib/lean"
    tools = root / "bin"
    env = dict(os.environ, LEAN_SYSROOT=str(root), LEAN_PATH=str(lib))
    env.pop("LEAN_CC", None)
    with tempfile.TemporaryDirectory(dir=target.parent, prefix="build-") as tmp:
        work = Path(tmp)
        def run(exe, *args):
            return sp.run([tools / (exe + ".exe"), *args], cwd=work, env=env,
                          check=True, stdout=sp.PIPE, timeout=300).stdout
        obj = run("llvm-ar", "p", lib / "libleancpp.a", "ir_interpreter.cpp.obj")
        (work / "interpreter.obj").write_bytes(bind_interpreter(obj))
        names = exports(lib)
        archives = []
        if extension:
            extension_info = extension(work, run)
            archives.append("tactics.a")
            extra = {s for s in symbols(work / archives[0]) if
                     re.fullmatch(rb"[A-Za-z_][A-Za-z_0-9]*", s) and not s.startswith(b"_Z")}
            if not extra or extra.intersection(names):
                raise ValueError("Missing or conflicting native symbols")
            names = sorted(extra.union(names))
        registry(names, work / "exports.s")
        (work / "Bridge.lean").write_bytes((HERE / "Bridge.lean").read_bytes())
        run("lean", "-j4", "-DwarningAsError=true", "-c", "Bridge.c", "Bridge.lean")
        run("leanc", "-c", "exports.s", "-o", "exports.o")
        pack = kernel.active()
        objects = [pack / f for f in kernel.SHARED] if pack else []
        inputs = ["interpreter.obj", "exports.o", HERE / "registry.c", *objects, *archives]
        run("leanc", "-O2", "Bridge.c", *inputs, "-o", "leansprint.exe")
        exe = work / "leansprint.exe"
        record = dict(root=str(root), revision=REV, symbols=len(names), **artifact(exe))
        if pack:
            driver = work / "lean-fast.exe"
            run("leanc", "-O2", *(pack / f for f in kernel.DRIVER), *inputs,
                "-Wl,--stack,104857600", "-Wl,--no-insert-timestamp", "-o", driver)
            record.update(kernel=pack.name, compiler=artifact(driver))
        if extension:
            record["tactics"] = extension_info
        (work / "build.json").write_text(json.dumps(record, indent=2), encoding="utf-8")
        target.mkdir(exist_ok=True)
        exe.replace(target / exe.name)
        if pack:
            driver.replace(target / driver.name)
        (work / "build.json").replace(target / "build.json")
    return record


if __name__ == "__main__":
    start = time.perf_counter()
    root = prefix("lean")
    dest = location()
    dest.parent.mkdir(parents=True, exist_ok=True)
    try:
        info = compile_worker(root, dest)
    except sp.CalledProcessError as exc:
        raise SystemExit(exc.stdout.decode("utf-8", errors="replace") or str(exc))
    print(json.dumps(dict(worker=str(installed(root)), seconds=round(time.perf_counter()-start, 3), **info)))
