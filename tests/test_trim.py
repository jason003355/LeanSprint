"""A smaller import list must preserve the other source and the declared interfaces."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import trim


class Narrow(unittest.TestCase):
    def test_only_one_plain_header(self):
        code = "/- import Mathlib -/\nimport Mathlib\n-- import Mathlib\n"
        self.assertEqual(trim.split(code, "A"), ("/- import Mathlib -/\n", "-- import Mathlib\n"))
        for code in ("", "import Mathlib.Init", "module\nimport Mathlib",
                     "import X\nimport Mathlib", "import Mathlib -- keep"):
            with self.assertRaises(ValueError):
                trim.split(code, "A")

    def test_original_probe_and_checked_projection(self):
        def run(job):
            self.assertEqual(job["modules"], ["A"])
            text = job["text"]
            token = text.split('logInfo ("')[1].split('"')[0]
            self.assertIn("theorem p", text)
            scan = "minimalRequiredModules" in text
            self.assertEqual("import Mathlib.Init" not in text, scan)
            detail = [9000 if scan else 30, [["Mathlib.Init"] if scan else [], [["p", ["True", ""]]]]]
            return dict(ok=True, output=token+json.dumps(detail)+"\n")
        with TemporaryDirectory() as folder, patch.object(trim, "call", side_effect=run) as call:
            path = Path(folder) / "A.lean"
            src = b"-- paper\r\nimport Mathlib\r\ntheorem p : True := trivial\r\n"
            path.write_bytes(src)
            stats = trim.narrow(Path(folder), ["A"], {"A"})
            self.assertEqual(call.call_count, 2)
            self.assertEqual(stats["modules"]["A"]["after"], 30)
            self.assertEqual(path.read_bytes(), src.replace(b"Mathlib", b"Mathlib.Init"))

    def test_reject_changed_definitions_and_unchecked_imports(self):
        ok = (4, ["Mathlib.Init"], [["p", ["T", "original"]]])
        for invalid in ((5, [], ok[2]), (2, [], [["p", ["T", "other"]]]),
                        (1, [], [["p", ["U", "original"]]])):
            with TemporaryDirectory() as folder, patch.object(trim, "inspect", side_effect=[ok, invalid]):
                path = Path(folder) / "A.lean"
                path.write_bytes(b"import Mathlib\n")
                with self.assertRaises(ValueError):
                    trim.narrow(Path(folder), ["A"], {"A"})
                self.assertEqual(path.read_bytes(), b"import Mathlib\n")
        with patch.object(trim, "call", return_value={"ok": False, "output": "missing syntax"}):
            with self.assertRaisesRegex(ValueError, "missing syntax"):
                trim.inspect("A", "source", suggest=False)


if __name__ == "__main__":
    unittest.main()
