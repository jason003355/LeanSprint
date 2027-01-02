"""Serve LeanSprint tools over local MCP stdio, or check a Windows installation."""
from __future__ import annotations

import argparse
import json
from multiprocessing import AuthenticationError
import os
from pathlib import Path
import platform
import subprocess as sp
import sys
import time

from batch import name
import coach
import engine
from solve import apply_checked

VERSIONS = ("2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05")
STRING = {"type": "string", "minLength": 1}
BOOLEAN = {"type": "boolean"}
POSITIVE = {"type": "integer", "minimum": 1}
NAMES = {"type": "array", "items": STRING, "minItems": 1, "maxItems": 32}
BASE = dict(module=dict(STRING, description="Lean module, e.g. Game.Main"),
            text=dict(STRING, description="Optional complete unsaved module text"))
TRIAL = dict(line=POSITIVE, column=POSITIVE, tactics=dict(NAMES, maxItems=16),
             approach=dict(STRING, description="Argument attempted with track"),
             need=dict(STRING, description="Suspected missing premise or helper with track"))
ITEM = dict(type="object", additionalProperties=False,
            properties=dict(**TRIAL, module=STRING, text=STRING, track=STRING, axioms=NAMES,
                            op=dict(type="string", enum=["check", "probe", "solve"])),
            required=["op", "module"])


def catalog(write=False):
    def entry(key, description, properties, *required):
        # A tracked probe or batch may update private history. Builds write
        # artifacts. Never label a write-enabled solver as read-only.
        readonly = key in ("history", "find", "check", "context") or (key == "solve" and not write)
        return dict(name="sprint_"+key, description=description,
                    annotations=dict(readOnlyHint=readonly, destructiveHint=key == "solve" and write,
                                     openWorldHint=key == "build"),
                    inputSchema=dict(type="object", properties=properties,
                                     required=list(required), additionalProperties=False))
    return [
        entry("context", "Read target lines, local context and matching prior proofs for up to eight modules in one "
              "call, without loading Lean. Supply a project-local donor file or tree if available. Defaults to "
              "whole proof holes. This read-only tool reports any omissions.",
              dict(modules=dict(NAMES, maxItems=8), donor=STRING, targets=NAMES, src=STRING), "modules"),
        entry("check", "Check saved or in-memory Lean source. Optional 'inputs' shows premises, data and proof fields. "
              "This is a preflight.", dict(**BASE, axioms=NAMES, inputs=NAMES), "module"),
        entry("probe", "Read the goal before a one-based line/column. Test independent tactics together. "
              "Set track to the theorem name to remember failed attempts and change strategy on a repeat.",
              dict(**BASE, **TRIAL, track=STRING), "module", "line"),
        entry("solve", "Try all open proof sites together. A trusted prior Lean file or tree must be project-local. "
              + ("Set write=true to save a complete preflight on an unchanged file." if write else
                 "Returns proposed edits without writing files."),
              dict(**BASE, donor=STRING, axioms=NAMES, tactics=dict(NAMES, maxItems=16),
                   **({"write": BOOLEAN} if write else {})), "module"),
        entry("find", "Resolve imported Lean names and nearby spellings with actual types. Imports default to Mathlib.",
              dict(queries=NAMES, imports=NAMES), "queries"),
        entry("batch", "Check, probe or solve several draft modules in one read-only request. Each probe requires line.",
              dict(requests=dict(type="array", minItems=1, maxItems=32, items=ITEM)), "requests"),
        entry("history", "Inspect local attempts for a tracked goal. Historical evidence only.",
              dict(module=STRING, track=STRING), "module", "track"),
        entry("build", "Run strict upstream Lake build on saved modules. Requires an ordinary Lake checkout.",
              dict(modules=NAMES), "modules"),
    ]


def validate(obj, schema):
    t = schema["type"]
    if t == "object":
        if (not isinstance(obj, dict) or set(obj) - schema["properties"].keys()
                or not set(schema["required"]) <= obj.keys()):
            raise ValueError("Check required and unexpected tool arguments")
        for key, value in obj.items():
            validate(value, schema["properties"][key])
    elif t == "array":
        if not isinstance(obj, list) or not schema["minItems"] <= len(obj) <= schema["maxItems"]:
            raise ValueError("Invalid argument list length")
        for item in obj:
            validate(item, schema["items"])
    elif t == "string":
        if not isinstance(obj, str) or not obj.strip() or ("enum" in schema and obj not in schema["enum"]):
            raise ValueError("Expected a nonempty string from the listed options")
    elif t == "boolean" and type(obj) is not bool:
        raise ValueError("Expected a boolean")
    elif t == "integer" and (type(obj) is not int or obj < 1):
        raise ValueError("Expected a positive integer")


def request(op, params):
    data = dict(params)
    data.pop("write", None)
    if op == "batch":
        items = []
        for entry in data["requests"]:
            args = dict(entry)
            key = args.pop("op")
            spec = next(item for item in catalog() if item["name"] == "sprint_" + key)
            validate(args, spec["inputSchema"])
            items.append(request(key, args))
        return dict(op=op, requests=items)
    if op in ("find", "build"):
        return dict(op=op, **data)
    data["modules"] = [name(data.pop("module"))]
    if "text" in data:
        data["text"] = data["text"].removeprefix("\ufeff").replace("\r\n", "\n")
    if op == "probe":
        if ("approach" in data or "need" in data) and "track" not in data:
            raise ValueError("Set track when recording an approach or missing premise")
        data.setdefault("tactics", ["skip"])
        if "track" in data:
            data["pivot"] = True
    if op == "solve":
        data["split"] = "tactics" not in data
        if "donor" in data:
            path = Path(data["donor"]).resolve()
            if not path.is_relative_to(Path.cwd().resolve()) or not path.exists():
                raise ValueError("Select a trusted previous version inside the project")
            data["donor"] = str(path)
    return dict(op=op, **data)


class Session:
    def __init__(self, options, private, budget=None):
        self.options, self.private = options, private
        self.budget = budget
        self.first_call = None
        self.pid = self.started = None

    def ready(self):
        if not self.pid:
            meta = engine.acquire(self.options)
            self.pid, self.started = meta["pid"], meta["started"]
            return meta

    def send(self, msg):
        self.ready()
        try:
            return engine.call(msg)
        except (FileNotFoundError, ConnectionRefusedError):
            # Idle expiry happened before sending. Never repeat a dispatched operation.
            self.pid = None
            self.ready()
            return engine.call(msg)

    def close(self):
        if self.private and self.started:
            try:
                if engine.call({"op": "stats"})["pid"] == self.pid:
                    engine.call({"op": "stop"})
            except (OSError, EOFError, AuthenticationError):
                pass


def execute(session, tool, args):
    validate(args, tool["inputSchema"])
    op = tool["name"].removeprefix("sprint_")
    if op == "context":
        import source_context
        return source_context.context(**args)
    if op == "history":
        return dict(scope="historical_evidence", batches=coach.history(name(args["module"]), args["track"]))
    if args.get("write") and "text" in args:
        raise ValueError("Write requires a saved source. Omit text.")
    result = session.send(request(op, args))
    if args.get("write"):
        result["written"] = bool(result.get("ok") and apply_checked(result))
    return result


def dispatch(message, session, tools):
    if not isinstance(message, dict) or message.get("jsonrpc") != "2.0" or not isinstance(message.get("method"), str):
        return dict(jsonrpc="2.0", id=None, error=dict(code=-32600, message="Invalid request"))
    if "id" not in message:
        return None
    reply = dict(jsonrpc="2.0", id=message["id"])
    method, p = message["method"], message.get("params", {})
    if not isinstance(p, dict):
        return dict(reply, error=dict(code=-32602, message="Expected an object"))
    if method == "initialize":
        version = p.get("protocolVersion")
        payload = dict(protocolVersion=version if version in VERSIONS else VERSIONS[0],
                       capabilities=dict(tools={}), serverInfo=dict(name="leansprint", version="0.4.2"))
    elif method == "tools/list":
        payload = dict(tools=list(tools.values()))
    elif method == "ping":
        payload = {}
    elif method == "tools/call":
        key = p.get("name")
        if not isinstance(key, str) or key not in tools:
            return dict(reply, error=dict(code=-32602, message="Unknown tool"))
        try:
            start = time.monotonic()
            if session.first_call is None:
                session.first_call = start
            data = execute(session, tools[key], p.get("arguments", {}))
            if isinstance(data, dict):
                now = time.monotonic()
                timing = dict(tool_s=round(now-start, 3))
                if isinstance(session.budget, int):
                    timing["session_remaining_s"] = round(max(0, session.budget-(now-session.first_call)), 1)
                data = dict(data, timing=timing)
            payload = dict(content=[dict(type="text", text=json.dumps(data, ensure_ascii=False))],
                           isError=False)
        except (ValueError, OSError, EOFError, AuthenticationError, RuntimeError, sp.SubprocessError) as exc:
            payload = dict(isError=True, content=[dict(type="text", text=str(exc))])
    else:
        return dict(reply, error=dict(code=-32601, message="Unknown method"))
    return dict(reply, result=payload)


def stdio(session, write):
    tools = {t["name"]: t for t in catalog(write)}
    for line in sys.stdin.buffer:
        if not line.strip():
            continue
        try:
            msg = json.loads(line)
        except (ValueError, UnicodeError):
            reply = dict(jsonrpc="2.0", id=None, error=dict(code=-32700, message="Invalid JSON"))
        else:
            reply = dispatch(msg, session, tools)
        if reply is not None:
            sys.stdout.buffer.write((json.dumps(reply, ensure_ascii=False, separators=(",", ":")) + "\n").encode())
            sys.stdout.buffer.flush()


def doctor(session, library):
    start = time.perf_counter()
    result = dict(ok=False, system=platform.platform(), python=platform.python_version(),
                  project=str(Path.cwd()), revision=engine.revision(), stage="toolchain")
    try:
        version = sp.run(["lean", "--version"], capture_output=True, text=True, encoding="utf-8",
                         errors="replace", timeout=30)
        result["lean"] = (version.stdout + version.stderr).strip()[-800:]
        if version.returncode:
            raise ValueError(result["lean"])
        result["stage"] = "service"
        meta = session.ready()
        result["service"] = {k: meta.get(k) for k in ("pid", "runtime", "cache", "native_tactics", "packed",
                                                     "worker", "started", "workers", "threads")}
        result["startup_s"] = round(time.perf_counter() - start, 3)
        result["stage"] = "import"
        source = f"import {name(library)}\nexample (n : Nat) : n = n := rfl\n"
        runs = []
        for _ in range(2):
            t = time.perf_counter()
            check = session.send(dict(op="check", modules=["LeanSprintDoctor"], text=source))
            if not check.get("ok"):
                raise ValueError(check["output"])
            runs.append(dict(seconds=round(time.perf_counter()-t, 4), mode=check["mode"]))
        result.update(imported=library, checks=runs, ok=True, stage="ready")
    except (OSError, EOFError, ValueError, RuntimeError, AuthenticationError, sp.SubprocessError) as exc:
        result["error"] = str(exc)
    print(json.dumps(result, ensure_ascii=False))
    return int(not result["ok"])


def main(argv, *, diagnose=False):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--project", type=Path, default=Path.cwd())
    cli.add_argument("--cache", type=Path)
    cli.add_argument("--threads", type=int)
    cli.add_argument("--workers", type=int)
    cli.add_argument("--portable", action="store_true")
    if diagnose:
        cli.add_argument("--import", dest="library", default="Init")
    else:
        cli.add_argument("--allow-write", action="store_true", help="Allow explicit sprint_solve(write=true)")
        cli.add_argument("--private", action="store_true", help="Stop a dedicated service on EOF")
        cli.add_argument("--budget-seconds", type=int, help="Show remaining time from the first MCP tool call")
    args = cli.parse_args(argv)
    if not diagnose and args.budget_seconds is not None and args.budget_seconds < 1:
        cli.error("The session budget must be positive")
    options = []
    if args.cache:
        options.extend(["--cache", str(args.cache.resolve())])
    if args.portable:
        options.append("--portable")
    for key in ("threads", "workers"):
        value = getattr(args, key)
        if value is not None:
            if value < 1:
                cli.error("Workers and threads must be positive")
            options.extend(["--" + key, str(value)])
    os.chdir(args.project.resolve())
    session = Session(options, diagnose or args.private, None if diagnose else args.budget_seconds)
    try:
        if diagnose:
            return doctor(session, args.library)
        stdio(session, args.allow_write)
        return 0
    finally:
        session.close()
