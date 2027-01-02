"""Dependency planning and axiom policy adapted from LeanFlow (MIT)."""
from enum import IntFlag
from pathlib import Path
import re

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


class DeclarationError(ValueError):
    """Lean rejected a module while we were assembling provisional imports."""


class Import(IntFlag):
    ORDINARY = 0
    PUBLIC = 1
    META = 2
    ALL = 4

    def render(self, module):
        return (("public " if self & Import.PUBLIC else "") +
                ("meta " if self & Import.META else "") +
                ("import all " if self & Import.ALL else "import ") + module)


# Lean accepts numeric subscripts after the first character of an identifier.
_SUBSCRIPTS = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")


def name(s):
    if not all(not p.startswith("'") and p.replace("'", "a").isidentifier()
               for p in s.translate(_SUBSCRIPTS).split(".")):
        raise ValueError(f"Expected a plain dotted Lean name, got {s!r}")
    return s


def header(text, path):
    """Read conventional one-line Lean imports. Skip nested block comments."""
    modern, imports, depth, start = False, [], 0, 0
    for n, line in enumerate(text.split("\n")):
        i, visible = 0, ""
        while i < len(line):
            if not depth and line.startswith("--", i):
                break
            if line.startswith("/-", i):
                depth += 1
                i += 2
                visible += " "
            elif depth and line.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if not depth:
                    visible += line[i]
                i += 1
        words = visible.split()
        if not words:
            continue
        if words == ["module"] and not modern and not imports:
            modern = True
        elif "import" in words[:3]:
            flags = Import.ORDINARY
            if words[:1] == ["public"]:
                flags |= Import.PUBLIC
                words.pop(0)
            if words[:1] == ["meta"]:
                flags |= Import.META
                words.pop(0)
            if words[:2] == ["import", "all"]:
                flags |= Import.ALL
                words.pop(1)
            if (words[:1] != ["import"] or len(words) != 2 or depth or (flags and not modern)
                    or (flags & Import.ALL and flags & Import.PUBLIC)):
                raise ValueError(f"{path}:{n+1}: unsupported import header. Use Lake.")
            imports.append((name(words[-1]), flags))
        elif words[0] in ("prelude", "module") or "import" in words[:4]:
            raise ValueError(f"{path}:{n+1}: unsupported header. Use Lake.")
        else:
            break
        start = n + 1
    return modern, imports, start


def stamp(path):
    try:
        st = path.stat()
        return st.st_mtime_ns, st.st_size, st.st_ino, st.st_ctime_ns
    except FileNotFoundError:
        return 0, 0


_SCOPE = re.compile(
    r"(?m)^[ \t]*(?:(?:noncomputable|public|private|meta)[ \t]+)*(section|mutual|end)[ \t\r]*$")


def anonymous_sections(body):
    """Count conventional anonymous sections that Lean closes at a file boundary."""
    if "section" not in body:
        return 0
    from premises import without_comments

    stack = []
    for token in _SCOPE.finditer(without_comments(body)):
        if token[1] == "end":
            if stack:
                stack.pop()
        else:
            stack.append(token[1])
    # Never complete an unfinished mutual block on the user's behalf.
    return 0 if "mutual" in stack else len(stack)


class Batch:
    stage_flags = None

    def __init__(self, src, lib, targets, use_built=False, overlay=None, verified=None, *,
                 all_sources=False):
        self.overlay = overlay or {}
        self.verified = verified or {}
        self.use_built = use_built
        self.all_sources = all_sources
        self.src, self.lib = src, lib
        self.targets = list(dict.fromkeys(name(s) for s in targets))
        self.order, self.active, self.seen = [], [], {}
        self.files, self.dependencies = {}, {}
        self.sources, self.artifacts, self.observed = {}, {}, {}
        self.config = self.configuration()
        for target in self.targets:
            self.visit(target)
        kinds = {self.files[n][0] for n in self.order}
        if len(kinds) != 1:
            raise ValueError("Mixed legacy and module sources. Check separately with Lake.")
        self.modern = kinds.pop()
        # A module can have both a public import and a private import-all edge.
        # Keep the original order and every distinct visibility/phase choice.
        imports = {}
        for n in self.order:
            for dep, flags in self.files[n][1]:
                if dep not in self.files:
                    imports[dep, flags] = None
                elif flags & (Import.META | Import.ALL):
                    raise ValueError(f"Compile {dep} before checking a meta or import-all edge")
        self.frontier = tuple(imports)

    def read_source(self, path, stamp):
        body = self.overlay[path] if path in self.overlay else path.read_text(encoding="utf-8-sig")
        return (body, *header(body, path))

    def visit(self, n):
        if n in self.active:
            raise ValueError("Import cycle: " + " -> ".join(self.active + [n]))
        if n in self.seen:
            return self.seen[n]
        path = self.src / (n.replace(".", "/") + ".lean")
        obj = self.lib / (n.replace(".", "/") + ".olean")
        sm, om = stamp(path), stamp(obj)
        self.observed[path] = sm
        self.observed[obj] = om
        rel = path.relative_to(self.src)
        if not sm[0] and path not in self.overlay:
            if n in self.targets or rel in self.verified:
                raise ValueError(f"Missing target {path}. Check the source root.")
            self.artifacts[obj] = om
            self.seen[n] = False
            return False
        self.sources[path] = sm
        body, modern, imports, start = self.read_source(path, sm)
        self.active.append(n)
        if rel in self.verified:
            dirty = self.verified[rel] != sm
        else:
            dirty = not self.use_built and om[0] < sm[0]
        inline = self.all_sources or n in self.targets or path in self.overlay or not om[0] or dirty
        for dep, _ in imports:
            changed = self.visit(dep)
            # Recheck every intermediate importer, including both arms of a diamond.
            # A verified private library already checked each imported API.
            # A newer implementation may expose exactly the previous interface.
            inline |= changed or (rel not in self.verified and not self.use_built
                                  and self.seen_time(dep) > om[0])
        self.active.pop()
        self.dependencies[n] = tuple(dep for dep, _ in imports)
        if inline:
            self.files[n] = modern, imports, start, path, body
            self.order.append(n)
        else:
            self.artifacts[obj] = om
        self.seen[n] = inline
        return inline

    def impact(self):
        """Report structural build costs, including already compiled branches."""
        depth, parent, broad, affected = {}, {}, [], set()
        for n, deps in self.dependencies.items():
            earlier = (d for d in deps if d in depth)
            parent[n] = max(earlier, key=depth.get, default=None)
            depth[n] = 1 + depth.get(parent[n], 0)
            if "Mathlib" in deps:
                broad.append(n)
                affected.add(n)
            elif any(d in affected for d in deps):
                affected.add(n)
        chain = []
        n = max(depth, key=depth.get)
        while n:
            chain.append(n)
            n = parent[n]
        return dict(local_modules=len(depth), longest_chain=chain[::-1],
                    mathlib_entries=broad, mathlib_consumers=len(affected))

    def seen_time(self, dep):
        return self.artifacts.get(self.lib / (dep.replace(".", "/") + ".olean"), (0,))[0]

    @staticmethod
    def configuration():
        return tuple(stamp(Path(p)) for p in
                     ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"))

    def key(self):
        if self.stage_flags is not None:
            return "stage", self.targets[0], self.config
        return self.modern, self.frontier, tuple(sorted(self.artifacts.items())), self.config

    def render(self, declarations, *, through=None, profile=None):
        if profile is not None and through is None:
            raise ValueError("Profiling requires a focused prefix")
        if self.stage_flags is not None:
            if len(self.targets) != 1 or self.order != self.targets or declarations or through:
                raise ValueError("A staged source requires compiled imports and one exact file")
            _, _, start, path, body = self.files[self.targets[0]]
            return body, {i: (path, i) for i in range(start+1, body.count("\n")+2)}
        if through is not None and (len(self.targets) != 1 or type(through) is not int):
            raise ValueError("Focus needs one module and an integer body line")
        lines = ["module"] if self.modern else []
        for dep, flags in self.frontier:
            lines.append(flags.render(dep))
        mapping = {}
        for n in self.order:
            _, _, start, path, body = self.files[n]
            lines.extend(["", "section"])
            lines_in_file = body.split("\n")
            partial = through is not None and n == self.targets[0]
            if partial and not (start < through <= len(lines_in_file) and
                                lines_in_file[through - 1].strip()):
                raise ValueError("End focus on a nonblank body line in the selected file")
            if partial and profile is not None:
                first, budget = profile
                if (type(first) is not int or type(budget) is not int or budget < 1 or
                        not start < first <= through or not lines_in_file[first-1].strip()):
                    raise ValueError("Profile from a declaration in the prefix with a positive budget")
            for pos, line in enumerate(lines_in_file[start:through if partial else None], start + 1):
                if partial and profile is not None and pos == first:
                    # The profiler counts raw heartbeats. One maxHeartbeats unit
                    # is 1000 raw ticks. Keep nodes using over half the budget.
                    lines.extend([f"set_option maxHeartbeats {budget} in",
                                  "set_option trace.profiler.useHeartbeats true in",
                                  f"set_option trace.profiler.threshold {budget * 500} in",
                                  "set_option trace.profiler true in"])
                lines.append(line)
                mapping[len(lines)] = (path, pos)
            # A bare end can close the file's own noncomputable section,
            # leaving earlier open commands visible in the next source.
            if not partial:
                lines.extend(["end"] * (1 + anonymous_sections(body)))
        lines.extend("#print axioms " + n for n in declarations)
        return "\n".join(lines) + "\n", mapping

    def unchanged(self):
        return self.configuration() == self.config and all(
            stamp(p) == s for p, s in self.observed.items()
        )


_TIMED = re.compile(r"(?m)^[ \t]*\[([\w'.]+)\] \[([0-9]+(?:\.[0-9]+)?)\][ \t]+(.*)$")


def profile_report(output, source, first, through, budget):
    """Keep Lean's diagnostics and summarize nested profiler output in original file coordinates."""
    lines = source.split("\n")
    numbers = {}
    for i in range(first, through+1):
        snippet = "".join(lines[i-1].split())
        # A multiline pretty-printed "have ... :=" may share a source line
        # with its right-hand side. Accept only unique matches in this range.
        lhs, sep, _ = snippet.partition(":=")
        for key in {snippet, lhs+sep}:
            numbers[key] = None if key in numbers else i
    steps, apps, messages = {}, {}, []
    for block in re.split(r"(?m)(?=^\S)", output):
        if not _TIMED.match(block):
            messages.append(block)
            continue
        for cls, raw, detail in _TIMED.findall(block):
            cost = round(float(raw)/1000, 1)
            if cls == "Elab.step":
                snippet = "".join(detail.lstrip(" ✅️💥❌").split())
                if len(snippet) > 4 and (i := numbers.get(snippet)):
                    steps[i] = max(cost, steps.get(i, 0))
            elif cls == "Elab.app.args" and (m := re.search(r"`@?([\w'.!?]+)`", detail)):
                apps[m[1]] = max(cost, apps.get(m[1], 0))
    return "".join(messages).rstrip(), dict(
        first=first, budget=budget,
        steps=[dict(line=i, text=lines[i-1].strip()[:200], heartbeats=steps[i])
               for i in sorted(steps, key=steps.get, reverse=True)[:3]],
        applications=[dict(name=n, heartbeats=apps[n])
                      for n in sorted(apps, key=apps.get, reverse=True)[:3]])


def report(out, failed, declarations, mapping):
    def location(match):
        p = mapping.get(int(match[1]))
        return f"{p[0]}:{p[1]}:" if p else match[0]
    out = re.sub(r"(?m)^<stdin>:(\d+):", location, out)
    if failed:
        return False, out
    results = {}
    for m in re.finditer(r"(?m)^'([^\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", out):
        results[m[1]] = {s.strip() for s in (m[2] or "").split(",") if s.strip()}
    for decl in declarations:
        if decl not in results:
            raise ValueError(f"No exact axiom report for {decl}. Use its full name.")
        extra = results[decl] - ALLOWED
        if extra:
            raise ValueError(f"{decl} depends on {', '.join(sorted(extra))}")
    return True, out
