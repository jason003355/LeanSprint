"""Build a private, source-pinned Lean kernel and command-line driver for Windows x64."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PATCH = HERE / "kernel" / "visitors.diff"
LOADER = HERE / "kernel" / "loader.diff"
AXIOMS = HERE / "kernel" / "print.diff"
REGIONS = HERE / "kernel" / "regions.h"
TABLES = HERE / "kernel" / "tables.lean.inc"
BASE = Path.home() / ".leansprint" / "kernels"
UNITS = ("kernel/expr_eq_fn.cpp", "kernel/replace_fn.cpp", "kernel/instantiate.cpp",
         "library/module.cpp", "util/shell.cpp", "shell/lean.cpp")
TREE = "fef3ee0e8f1ccd6827581b4168a7d80a0f9f3a72dcbb4c7d2fae5320c10cefbb"
ENVIRONMENT = "e7b97a029388b84c3f69c58e8df9e30064415e34a863781e1843e8c6c15e0e8f"
PRINT = "fe14f5d5a25f4d5c3448a4eef029500e67d55e53a6e4a53ec3b6644c549fd703"
SHARED = ("equality.o", "visitors.o", "module.o", "environment.o", "print.o")
DRIVER = ("shell.o", "driver.o")
OBJECTS = SHARED + DRIVER
MSYS = "https://repo.msys2.org/mingw/clang64/mingw-w64-clang-x86_64-"
MINGW = "-14.0.0.r777.g38da246f8-2-any.pkg.tar.zst"
PACKAGES = {
    "headers": (
        "https://github.com/leanprover/lean-llvm/releases/download/23.1.1/"
        "lean-llvm-x86_64-w64-windows-gnu.tar.zst",
        "ebeebc78a66cd9b13300add1ceff7d4dcd93f1181f8e61abad3460a0bb173bfc",
        ("lean-llvm/include/c++", "lean-llvm/lib/clang/23/include")),
    "mingw": (MSYS + "headers" + MINGW,
              "7eafdb083e78f8d6be90016e0012b6e69cd93705d8e8d99b8e397a2bf3c8cda4",
              ("clang64/include",)),
    "winpthreads": (MSYS + "winpthreads" + MINGW,
                    "261378f3d8b0bd4bb8f9c876db06af3610b3180dd003b95709640a5c2f3d83e3",
                    ("clang64/include",)),
    "gmp": (MSYS + "gmp-6.3.0-3-any.pkg.tar.zst",
            "da7d04364530c7e365e2c0f4eca868517086bde6133252139f4088ff88e804ed",
            ("clang64/include/gmp.h",)),
}


def location():
    files = (Path(__file__), PATCH, LOADER, REGIONS, AXIOMS, TABLES)
    key = hashlib.sha256(b"\0".join(f.read_bytes() for f in files)).hexdigest()
    return BASE / key[:20]


def active():
    path = location()
    if not path.exists():
        return None
    import native
    info = json.loads((path / "build.json").read_text("utf-8"))
    if (info.get("revision") != native.REV or info.get("tree") != TREE or
            info.get("objects") != {f: native.file_digest(path / f) for f in OBJECTS}):
        raise ValueError("Stale kernel objects. Rebuild the private kernel.")
    return path


def fetch(work):
    import native
    repo = work / "upstream"
    sp.run(["git", "init", "-q", repo], check=True)
    def git(*args):
        sp.run(["git", "-c", "core.autocrlf=false", *args], cwd=repo, check=True, timeout=600)
    git("remote", "add", "origin", "https://github.com/leanprover/lean4.git")
    git("fetch", "--depth=1", "--no-tags", "--filter=blob:none", "origin", native.REV)
    git("sparse-checkout", "init", "--cone")
    git("sparse-checkout", "set", "src/kernel", "src/runtime", "src/library",
        "src/util", "src/initialize", "src/shell")
    git("checkout", "--detach", "FETCH_HEAD")
    for key, (url, _, _) in PACKAGES.items():
        sp.run(["curl.exe", "-fsSL", "--retry", "2", "--proto", "=https",
                "--proto-redir", "=https", "-o", work / (key + ".tar.zst"), url],
               check=True, timeout=900)
    return repo, work


def index_imports(source, code):
    """Specialize the pinned importer while keeping the public module's ABI intact.

    Lean's native libraries reference compiler-generated specializations of
    finalizeImport by name. Keep the original. Derive a private copy from
    the same source, parameterizing just its two map-building loops.
    """
    first = source.index("def finalizeImport (s : ImportState)")
    stop = source.index("/--", source.index("realizeMapRef :=", first))
    fn = source[first:stop]
    init = fn.index("  let mut const2ModIdx : Std.HashMap")
    begin = fn.index("  for h : modIdx in *...moduleData.size do", init)
    end = fn.index("  let exts ← mkInitialExtensionStates", begin)
    loops = fn[begin:end]
    loops = loops.replace("    let data := moduleData[modIdx]",
                          "    if modIdx < start then continue\n"
                          "    if modIdx >= stop then break\n"
                          "    let data := moduleData[modIdx]", 1)
    loops = loops.replace("modules.filter (·.isExported)", "(modules.extract start stop).filter (·.isExported)")
    code += """

private def buildImportRange (s : ImportState) (modules : Array ImportedModule)
    (moduleData irData : Array ModuleData) (isModule : Bool)
    (tables : ImportTables) (start stop : Nat) : IO ImportTables := do
  let mut const2ModIdx := tables.indices
  let mut privateConstantMap := tables.internal
  let mut publicConstantMap := tables.external
""" + loops + "  return ⟨const2ModIdx, privateConstantMap, publicConstantMap⟩"
    body = """  let build := buildImportRange s modules moduleData irData isModule
  let initial : ImportTables :=
    ⟨.emptyWithCapacity (numPrivateConsts + numExtraConsts),
     .emptyWithCapacity numPrivateConsts, .emptyWithCapacity numPublicConsts⟩
  let ⟨const2ModIdx, privateConstantMap, publicConstantMap⟩ ←
    importTables modules isModule loadIRSig numPrivateConsts numExtraConsts numPublicConsts initial build
"""
    fn = "private " + fn[:init].replace("def finalizeImport", "def finalizeIndexedImport") + body + fn[end:]
    call = "    finalizeImport (leakEnv := leakEnv)"
    tail = source[stop:].replace(call, "    finalizeIndexedImport (leakEnv := leakEnv)", 1)
    return source[:stop] + code + "\n\n" + fn + tail


def prepare(work, repo, packages, root, revision):
    import native
    src = repo / "src"
    headers = [p.relative_to(src).as_posix()
               for d in ("kernel", "util", "runtime", "library", "initialize")
               for p in (src / d).rglob("*.h")]
    sources = {name: (src / name).read_bytes().replace(b"\r\n", b"\n")
               for name in sorted([*UNITS, *headers])}
    fingerprint = native.digest(b"\0".join(
        name.encode() + b"\0" + data for name, data in sources.items()))
    if fingerprint != TREE:
        raise ValueError("Unexpected Lean source or headers. Use the pinned checkout.")
    for name, expected in (("Lean/Environment.lean", ENVIRONMENT), ("Lean/Elab/Print.lean", PRINT)):
        source = (root / "src/lean" / name).read_bytes().replace(b"\r\n", b"\n")
        if native.digest(source) != expected:
            raise ValueError(f"Unexpected toolchain source for {name}")
        sources[name] = source
    sources["library/regions.h"] = REGIONS.read_bytes()
    for name, content in sources.items():
        path = work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
    for key, (_, expected, members) in PACKAGES.items():
        package = packages / (key + ".tar.zst")
        if native.file_digest(package) != expected:
            raise ValueError(f"Unexpected compiler headers in {package}")
        sp.run(["tar.exe", "-xf", package, *members], cwd=work, check=True, timeout=180)
    sp.run(["git", "apply", "--no-index", "--unidiff-zero", "--whitespace=error", PATCH, LOADER, AXIOMS],
           cwd=work, check=True)
    environment = work / "Lean/Environment.lean"
    indexed = index_imports(environment.read_text("utf-8"), TABLES.read_text("utf-8"))
    environment.write_text(indexed, "utf-8", newline="\n")
    (work / "githash.h").write_text(f'#define LEAN_GITHASH "{revision}"\n', "ascii")
    # A single translation unit lets the compiler inline the four substitution
    # callbacks. The same dispatch on expression kinds serves regular visitors.
    (work / "visitors.cpp").write_text(
        '#include "kernel/replace_fn.cpp"\n#include "kernel/instantiate.cpp"\n', "ascii")


def compile_objects(root, work, output):
    args = [root / "bin/clang.exe", "-std=c++20", "-x", "c++", "-c", "-O3",
            "-DNDEBUG", "-DLEAN_EXPORTING", "-DLEAN_MULTI_THREAD", "-DLEAN_USE_GMP",
            '-DLEAN_BUILD_TYPE="Release"', "-DLEAN_WINDOWS", "-DWIN32_LEAN_AND_MEAN",
            "-DLEAN_WIN_STACK_SIZE=104857600", "-DLEAN_MMAP", "-DLEAN_CHECK_OLEAN_VERSION",
            "-nostdinc", "-I", work, "-I", root / "include", "-isystem", "lean-llvm/include/c++/v1",
            "-isystem", "lean-llvm/lib/clang/23/include", "-isystem", "clang64/include"]
    output.mkdir()
    def compile_one(item):
        source, target = item
        sp.run([*args, source, "-o", output / target], cwd=work, check=True, timeout=300)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(compile_one, zip((UNITS[0], "visitors.cpp", *UNITS[3:]), (*SHARED[:3], *DRIVER))))
    env = dict(os.environ, LEAN_SYSROOT=str(root), LEAN_PATH=str(root / "lib/lean"))
    env.pop("LEAN_CC", None)
    for name, obj in zip(("Lean/Environment", "Lean/Elab/Print"), SHARED[3:]):
        sp.run([root / "bin/lean.exe", "-j4", "-DwarningAsError=true", "-c",
                name + ".c", name + ".lean"], env=env, cwd=work, check=True, timeout=300)
        sp.run([root / "bin/leanc.exe", "-O2", "-c", name + ".c", "-o", output / obj],
               env=env, cwd=work, check=True, timeout=300)


def install(root, repo=None, packages=None):
    import native
    dest = location()
    dest.parent.mkdir(parents=True, exist_ok=True)
    if active():
        return dest
    with TemporaryDirectory(dir=dest.parent, prefix="sources-") as tmp:
        work = Path(tmp)
        if repo is None:
            repo, packages = fetch(work)
        prepare(work, repo, packages, root, native.REV)
        pack = work / "objects"
        compile_objects(root, work, pack)
        record = dict(revision=native.REV, tree=TREE,
                      objects={f: native.file_digest(pack / f) for f in OBJECTS})
        (pack / "build.json").write_text(json.dumps(record, indent=2), encoding="utf-8")
        pack.rename(dest)
    return active()


def main():
    import native
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fetch", action="store_true", help="Fetch the pinned Lean sources and build headers")
    cli.add_argument("--source", type=Path, help="Local Lean source checkout")
    cli.add_argument("--packages", type=Path, help="Local directory containing the four pinned .tar.zst files")
    cli.add_argument("--lean", default="lean", help="Official Lean 4.36.0 executable")
    args = cli.parse_args()
    if not ((args.fetch and not args.source and not args.packages) or
            (not args.fetch and args.source and args.packages)):
        cli.error("Choose --fetch or both --source and --packages")
    root = native.prefix(args.lean)
    pack = install(root, args.source.resolve() if args.source else None,
                   args.packages.resolve() if args.packages else None)
    target = native.location()
    if not (target / "build.json").exists():
        target.parent.mkdir(parents=True, exist_ok=True)
        native.compile_worker(root, target)
    print(json.dumps(dict(kernel=str(pack), worker=str(native.installed(root)),
                          compiler=str(native.compiler(root)))))


if __name__ == "__main__":
    main()
