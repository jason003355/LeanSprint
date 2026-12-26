# Build the LeanSprint installer

From a clean checkout of the release tag, run these commands with Git and Python 3.11 or later. Choose an empty output location for the ZIP and a new directory for the test installation.

```sh
python distribution/build.py LeanSprint-0.3.0.zip
python LeanSprint-0.3.0.zip --skills-dir ./check/skills
python check/skills/leansprint/examples/revision/demo.py
```

The last command needs Lean 4.36.0 and Lake. It runs in a temporary project.

The ZIP contains a Python installer and a `leansprint` directory. You can also extract that directory manually. The installer uses `$CODEX_HOME/skills` when `CODEX_HOME` is set and `~/.codex/skills` otherwise. It stops if the target already exists.

The build includes the runtime, skill instructions, examples, guides, citation, license and attribution notices. The source checkout also contains the tests and benchmark scripts.
