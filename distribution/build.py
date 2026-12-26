"""Build the official installer from tracked runtime files only."""
from pathlib import Path
import subprocess
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
paths = subprocess.check_output([
    "git", "ls-files", "-z", "--", "SKILL.md", "LICENSE", "NOTICE", "CITATION.cff", "licenses",
    "agents", "examples", "references", "scripts",
], cwd=root).decode("utf-8").strip("\0").split("\0")
entries = {"__main__.py": root / "distribution" / "installer.py"}
entries.update({f"leansprint/{p}": root / p for p in paths})
with ZipFile(sys.argv[1], "x") as archive:
    for name, path in sorted(entries.items()):
        member = ZipInfo(name, (2026, 12, 26, 0, 0, 0))
        member.external_attr = 0o100644 << 16
        archive.writestr(member, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
print(f"Packed {len(entries)} files.")
