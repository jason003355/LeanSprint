from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"scripts"))
import codex_https as agent


class LaunchTests(unittest.TestCase):
    def test_no_persistent_settings_or_shell_interpolation(self):
        with tempfile.TemporaryDirectory(prefix="CLI 目录 ") as directory:
            exe = Path(directory).resolve() / "codex.exe"
            exe.touch()
            args = ["-m", "chosen", "--ephemeral", "literal $leansprint & empty ; quoted '字'"]
            cmd = agent.command(exe, args)
            self.assertEqual(cmd[:2], [str(exe), "exec"])
            self.assertEqual(cmd[-len(args):], args)
            self.assertEqual(cmd.count("-c"), len(agent.SETTINGS))
            self.assertIn("model_providers.openai_https.supports_websockets=false", cmd)
            self.assertIn("model_providers.openai_https.requires_openai_auth=true", cmd)
            self.assertEqual([x for x in cmd if "base_url=" in x],
                             ['model_providers.openai_https.base_url="https://chatgpt.com/backend-api/codex"'])
            self.assertEqual(list(exe.parent.iterdir()), [exe])
            with self.assertRaises(ValueError):
                agent.command(exe, [])

    def test_requires_explicit_cli(self):
        for p in [Path("codex.exe"), Path(__file__).resolve()]:
            with self.assertRaises(ValueError):
                agent.command(p, ["run"])
