"""Run one Windows codex exec with the standard ChatGPT account over HTTPS."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess

SETTINGS = [
    "model_provider=\"openai_https\"",
    "model_providers.openai_https.name=\"OpenAI\"",
    "model_providers.openai_https.base_url=\"https://chatgpt.com/backend-api/codex\"",
    "model_providers.openai_https.wire_api=\"responses\"",
    "model_providers.openai_https.requires_openai_auth=true",
    "model_providers.openai_https.supports_websockets=false"
]


def command(exe, args):
    if not exe.is_absolute() or exe.name.lower() != "codex.exe" or not exe.is_file():
        raise ValueError("Select the absolute path to your installed codex.exe")
    if not args:
        raise ValueError("Pass a task or codex exec arguments after the executable path")
    return [str(exe), "exec", *(v for setting in SETTINGS for v in ("-c", setting)), *args]


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path, help="Absolute path to the Windows Codex CLI")
    parser.add_argument("args", nargs=argparse.REMAINDER, help="Standard codex exec arguments and prompt")
    args = parser.parse_args(argv)
    if os.name != "nt":
        parser.error("Use this launcher on Windows")
    return subprocess.run(command(args.exe, args.args)).returncode
