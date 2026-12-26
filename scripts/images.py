"""Private, explicitly prepared header images. One owner per project service."""
import hashlib
import json
from pathlib import Path

BASE = Path.home() / ".leansprint" / "imports"


class Image:
    def __init__(self, binary, batch, *, proofs=False):
        self.binary = json.loads(binary.with_name("build.json").read_text("utf-8"))["sha256"]
        header = [self.binary, str(Path.cwd().resolve()), batch.modern, batch.frontier]
        if proofs:
            header.append(["proofs", *batch.targets])
        key = hashlib.sha256(json.dumps(header).encode()).hexdigest()
        self.directory = BASE / key

    @staticmethod
    def files(parts):
        return ["index", "imports", *(f"modules-{i}" for i in range(parts))]

    def identity(self, folder, parts):
        files = [folder / name for name in self.files(parts)]
        meta = [p.stat() for p in files]
        if any(s.st_size >= 2**31 for s in meta):
            raise ValueError("Import image part exceeds the pinned Lean file size limit")
        return [self.binary, *[[s.st_size, s.st_mtime_ns] for s in meta]]

    def exists(self):
        try:
            saved = json.loads((self.directory / "ready").read_text("utf-8"))
            return (isinstance(saved, list) and len(saved) >= 3 and
                    self.identity(self.directory, len(saved) - 3) == saved)
        except (OSError, ValueError):
            return False

    def publish(self, staging):
        # Only this project's broker writes here. An interrupted publish is a miss.
        parts = len(list(staging.glob("modules-*")))
        record = self.identity(staging, parts)
        self.directory.mkdir(exist_ok=True)
        (self.directory / "ready").unlink(missing_ok=True)
        for name in self.files(parts):
            (staging / name).replace(self.directory / name)
        (staging / "ready").write_text(json.dumps(record), encoding="utf-8")
        (staging / "ready").replace(self.directory / "ready")
        return sum(item[0] for item in record[1:])
