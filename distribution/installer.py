"""Install the official LeanSprint release with Python's standard library."""
from pathlib import Path
import argparse
import os
import sys
import tempfile
import zipfile


def main():
    if sys.version_info < (3, 11):
        sys.exit("LeanSprint requires Python 3.11 or later.")
    parser = argparse.ArgumentParser(description="Install LeanSprint from the official ZIP.")
    parser.add_argument("--skills-dir", type=Path,
                        default=Path(os.environ.get("CODEX_HOME", Path.home() / ".codex")) / "skills")
    args = parser.parse_args()
    target = args.skills_dir.expanduser().absolute() / "leansprint"
    if target.exists() or target.is_symlink():
        sys.exit(f"Existing installation left intact: {target}\nChoose another directory with --skills-dir.")
    with zipfile.ZipFile(sys.argv[0]) as package:
        members = [item for item in package.infolist() if item.filename.startswith("leansprint/")]
        for item in members:
            if (any(part in ("", ".", "..") for part in item.filename.split("/"))
                    or "\\" in item.filename or ":" in item.filename):
                sys.exit("Invalid path in package.")
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
            package.extractall(tmp, members)
            folder = Path(tmp) / "leansprint"
            for name in ("SKILL.md", "LICENSE", "NOTICE", "CITATION.cff",
                         "licenses/LeanSprint-v0.1.0-MIT.txt", "scripts/kernel/NOTICE",
                         "scripts/kernel/LICENSE", "scripts/lean_batch.py", "examples/revision/demo.py"):
                if not (folder / name).is_file():
                    sys.exit(f"Incomplete package: {name}")
            folder.rename(target)
    print(f"Installed LeanSprint in {target}")
    print("Open a new Codex thread and ask to use $leansprint.")


if __name__ == "__main__":
    main()
