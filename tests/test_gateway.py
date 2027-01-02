"""Protocol framing, write guards and simultaneous native Windows clients."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import unittest
from unittest.mock import Mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import gateway

CLI = ROOT / "scripts" / "lean_batch.py"


class Tools(unittest.TestCase):
    def setUp(self):
        self.client = Mock()
        self.client.send.return_value = dict(ok=True)
        self.tools = {x["name"]: x for x in gateway.catalog()}

    def execute(self, key, args):
        return gateway.execute(self.client, self.tools["sprint_"+key], args)

    def test_permission_hints_cover_optional_writes(self):
        self.assertTrue(self.tools["sprint_history"]["annotations"]["readOnlyHint"])
        self.assertTrue(self.tools["sprint_check"]["annotations"]["readOnlyHint"])
        self.assertTrue(self.tools["sprint_solve"]["annotations"]["readOnlyHint"])
        self.assertFalse(self.tools["sprint_probe"]["annotations"]["readOnlyHint"])
        self.assertFalse(self.tools["sprint_batch"]["annotations"]["readOnlyHint"])
        self.assertFalse(self.tools["sprint_build"]["annotations"]["readOnlyHint"])
        write = {t["name"]: t for t in gateway.catalog(True)}["sprint_solve"]
        self.assertFalse(write["annotations"]["readOnlyHint"])
        self.assertTrue(write["annotations"]["destructiveHint"])

    def test_read_only(self):
        with self.assertRaises(ValueError):
            self.execute("solve", dict(module="Demo", write=True))
        with self.assertRaises(ValueError):
            self.execute("solve", dict(module="Demo", donor="../"))
        with self.assertRaises(ValueError):
            gateway.execute(self.client, gateway.catalog(True)[2], dict(module="A", text="x", write=True))
        self.client.send.assert_not_called()

    def test_protocol_validation_and_notifications(self):
        fn = lambda **msg: gateway.dispatch(dict(jsonrpc="2.0", **msg), self.client, self.tools)
        self.assertIsNone(fn(method="notifications/initialized"))
        self.assertEqual(fn(id=3, method="unknown")["error"]["code"], -32601)
        res = fn(id=4, method="tools/call", params=dict(name="sprint_probe", arguments=dict(module="A", line=True)))
        self.assertTrue(res["result"]["isError"])
        self.client.send.assert_not_called()
        self.execute("probe", dict(module="Demo", line=3, track="demo"))
        self.client.send.assert_called_with(dict(op="probe", modules=["Demo"], line=3, track="demo",
                                                tactics=["skip"], pivot=True))

    def test_probe_notes_require_a_stable_target(self):
        params = dict(module="Demo", line=3, approach="induct on time", need="monotonicity")
        with self.assertRaises(ValueError):
            self.execute("probe", params)
        self.client.send.assert_not_called()
        self.execute("probe", dict(params, track="result"))
        call = self.client.send.call_args.args[0]
        self.assertEqual(call["approach"], "induct on time")
        self.assertEqual(call["need"], "monotonicity")
        self.assertTrue(call["pivot"])

    def test_batch_revalidates_each_item(self):
        self.execute("batch", dict(requests=[dict(module="Demo", op="check"), dict(module="A", op="solve")]))
        self.client.send.assert_called_with(dict(op="batch", requests=[
            dict(op="check", modules=["Demo"]), dict(op="solve", modules=["A"], split=True)]))
        for item in (dict(module="Demo", op="probe"), dict(module="Demo", op="solve", write=True),
                     dict(module="X", op="stop"), dict(module="../Escape", op="check")):
            with self.assertRaises(ValueError):
                self.execute("batch", dict(requests=[item]))

    def test_stdio_negotiates_without_a_lean_service(self):
        with tempfile.TemporaryDirectory() as tmp:
            msgs = [dict(method="initialize", id=0, params=dict(protocolVersion="2025-06-18")),
                    dict(method="notifications/initialized"), dict(method="tools/list", id=1)]
            source = "\n".join(json.dumps(dict(jsonrpc="2.0", **x)) for x in msgs)
            p = sp.run([sys.executable, "-B", CLI, "mcp"], cwd=tmp, input=source,
                       text=True, capture_output=True, check=True, timeout=20)
            init, entries = map(json.loads, p.stdout.splitlines())
            self.assertEqual(init["result"]["protocolVersion"], "2025-06-18")
            self.assertEqual({r["name"] for r in entries["result"]["tools"]}, self.tools.keys())
            self.assertFalse(list(Path(tmp).iterdir()))

    @unittest.skipUnless(os.name == "nt", "Windows named pipe and launch mutex")
    def test_simultaneous_windows_start(self):
        with tempfile.TemporaryDirectory(prefix="LeanSprint 多进程 ") as tmp:
            Path(tmp, "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
            def run(*args):
                return sp.run([sys.executable, "-B", CLI, *args], cwd=tmp, timeout=180,
                              text=True, encoding="utf-8", capture_output=True)
            try:
                with ThreadPoolExecutor(max_workers=4) as pool:
                    results = list(pool.map(lambda _: run("start", "--direct", "--workers", "1"), range(4)))
                for result in results:
                    self.assertEqual(result.returncode, 0, result.stderr)
                group = [json.loads(result.stdout) for result in results]
                self.assertEqual(len({r["pid"] for r in group}), 1)
                self.assertEqual(sum(r["started"] for r in group), 1)
                self.assertIn("threads", run("start", "--direct", "--threads", "7").stderr)
            finally:
                run("stop")
