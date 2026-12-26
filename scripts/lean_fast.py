"""Single-file invocation of the private Lean 4 driver with the project's search path."""
from __future__ import annotations

import os
from pathlib import Path
import subprocess as sp
import sys

import kernel
import native


def compile_file(args):
    cache = None
    if args[:1] == ["--cache"]:
        if len(args) < 2:
            raise ValueError("--cache needs a matching built project")
        cache, args = Path(args[1]).resolve(), args[2:]
    elif args[:1] == ["--direct"]:
        args = args[1:]
    else:
        # Lake supplies LEAN_PATH plus any project-specific environment.
        return sp.call(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()),
                        "--direct", *args])
    if kernel.active() is None:
        raise ValueError("Build the private Windows compiler with scripts/kernel.py first")
    if cache:
        from from_cache import environment
        lean, lib, search = environment(cache)
        os.environ["LEAN_PATH"] = search
    else:
        lean = "lean"
    root = native.prefix(lean)
    import tactics
    if cache and (tactics.location(cache) / "build.json").exists():
        exe = tactics.installed(root, cache, lib, driver=True)
    else:
        exe = native.compiler(root)
    # The private binary does not live beside the stock standard library.
    dirs = list(filter(None, os.environ.get("LEAN_PATH", "").split(os.pathsep)))
    if root / "lib/lean" not in map(Path, dirs):
        dirs.append(str(root / "lib/lean"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(dirs), LEAN_SYSROOT=str(root))
    import regions
    regions.enabled(root, cache, env)
    if args == ["--print-prefix"]:
        print(root)
        return 0
    if args == ["--version"]:
        print(f"LeanSprint private compiler {kernel.location().name}, upstream", flush=True)
    return sp.call([exe, *args], env=env)


if __name__ == "__main__":
    try:
        sys.exit(compile_file(sys.argv[1:]))
    except (OSError, ValueError, sp.CalledProcessError) as e:
        sys.exit(f"lean-fast: {e}")
