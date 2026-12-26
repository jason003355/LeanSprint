"""Share pending modules on one local port scan. Each explicit call takes or checks work."""
from __future__ import annotations

import argparse
from contextlib import closing, contextmanager
import json
from pathlib import Path
import secrets
import sqlite3
import sys
import time
from tempfile import TemporaryDirectory

from batch import name
import brief
from paper import Passages
import sweep
import trial


def report(folder):
    if (folder / "port.json").is_file():
        data = brief.read(folder / "summary.json")
        status = brief.read(folder / "port.json")
        partial = bool(status.get("declaration_errors"))
    else:
        data, status = brief.progress(folder)
        partial = True
    if not status.get("live") or data.get("imports") != "provisional_declarations":
        raise ValueError("Run port on the project service before sharing a scan")
    return {name(r["module"]): r for r in data["modules"]}, status, partial


@contextmanager
def transaction(folder, live):
    # Never hold a database lock across a Lean request or source lookup.
    with closing(sqlite3.connect(folder / "work.sqlite", timeout=20)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        db.execute("CREATE TABLE IF NOT EXISTS session (live TEXT, project TEXT)")
        identity = live, str(Path.cwd())
        saved = db.execute("SELECT * FROM session").fetchone()
        if saved is None:
            db.execute("INSERT INTO session VALUES(?,?)", identity)
        elif saved != identity:
            raise ValueError("Use the original project and port scan")
        # Line zero reserves a whole module. Positive lines refer to the
        # original draft and never move as writers change their proof plans.
        db.execute("CREATE TABLE IF NOT EXISTS claims "
                   "(worker TEXT, module TEXT, ticket TEXT, size INTEGER, line INTEGER, PRIMARY KEY(module,line))")
        db.execute("CREATE TABLE IF NOT EXISTS latest (module TEXT PRIMARY KEY, summary TEXT, result TEXT)")
        yield db


def lookup(db, ticket):
    records = db.execute("SELECT worker, module, size FROM claims WHERE ticket=? ORDER BY rowid", (ticket,)).fetchall()
    if not records:
        raise ValueError("Stale or unknown ticket. Request the current assignment by worker name.")
    return records[0][0], list(dict.fromkeys(row[1] for row in records)), records[0][2]


def assigned_lines(db, ticket):
    return [n for n, in db.execute("SELECT line FROM claims WHERE ticket=? AND line>0 ORDER BY line", (ticket,))]


@contextmanager
def shared_submission(folder, live, ticket):
    """Serialize checks of one shared file only. Never lock the main queue during a trial."""
    with transaction(folder, live) as db:
        _, mods, _ = lookup(db, ticket)
        shared = assigned_lines(db, ticket)
    if not shared:
        yield
        return
    # SQLite's process lock is released even when a client exits mid-submit.
    # Take the latest plan *after* obtaining it. Other modules are independent.
    lock = folder / Path(*name(mods[0]).split(".")).with_suffix(".submit.sqlite")
    with closing(sqlite3.connect(lock, timeout=900)) as gate, gate:
        gate.execute("BEGIN IMMEDIATE")
        yield


def snapshot(db, modules):
    return {m: json.loads(r[0]) for m in modules
            if (r := db.execute("SELECT result FROM latest WHERE module=?", (m,)).fetchone())}


def checked(folder, row):
    mod = name(row["module"])
    rel = Path(*mod.split("."))
    text = rel.with_suffix(".lean").read_text("utf-8-sig")
    if sweep.digest(text) != row["source_sha256"]:
        raise ValueError(f"Refresh the draft for {mod}")
    goals = folder / rel.with_suffix(".goals.json")
    return dict(row=row, plan=brief.read(folder / rel.with_suffix(".plan.json")),
                goals=brief.read(goals) if goals.exists() else None)


def write_report(dest, latest, live):
    """Create ordinary trial output for a worker or for the integrating agent."""
    rows = []
    for mod, result in latest.items():
        rel = Path(*name(mod).split("."))
        row = result["row"]
        if row["module"] != mod or sweep.digest(rel.with_suffix(".lean").read_text("utf-8-sig")) != row["source_sha256"]:
            raise ValueError(f"Stale assignment for {mod}")
        sweep.write(dest / rel.with_suffix(".plan.json"), result["plan"])
        if result["goals"] is not None:
            sweep.write(dest / rel.with_suffix(".goals.json"), result["goals"])
        rows.append(row)
    summary = dict(scope="provisional_trial", imports="provisional_declarations", modules=rows,
                   live=live, errors=0, files=len(rows), ok=all(r["complete"] for r in rows))
    sweep.write(dest / "summary.json", summary)
    return dict(scope=summary["scope"], modules=len(rows), complete=sum(r["complete"] for r in rows))


def save_results(folder, live, ticket, results):
    with transaction(folder, live) as db:
        worker, mods, size = lookup(db, ticket)
        for mod, result in results.items():
            if mod not in mods or result["row"]["module"] != mod:
                raise ValueError("Unexpected trial module")
            db.execute("INSERT OR REPLACE INTO latest VALUES(?,?,?)",
                       (mod, json.dumps(result["row"]), json.dumps(result, ensure_ascii=False)))
            if result["row"]["complete"]:
                db.execute("DELETE FROM claims WHERE module=?", (mod,))
            elif assigned_lines(db, ticket):
                pending = {p["line"] for p in result["goals"]["pending"]}
                # Guided search can close another worker's goal too. A
                # superseded ticket must never change an accepted body.
                for other, line in db.execute(
                        "SELECT ticket, line FROM claims WHERE module=?", (mod,)).fetchall():
                    if line not in pending:
                        db.execute("DELETE FROM claims WHERE module=? AND line=?", (mod, line))
                        if other != ticket:
                            db.execute("UPDATE claims SET ticket=? WHERE ticket=?",
                                       (secrets.token_hex(8), other))
        db.execute("UPDATE claims SET ticket=? WHERE ticket=?", (secrets.token_hex(8), ticket))
        return worker, size


def submit(folder, rows, live, ticket, edits, split, fix, budget):
    """Recheck all accepted terms with the edits. A stale writer can never publish."""
    with shared_submission(folder, live, ticket):
        return check_submission(folder, rows, live, ticket, edits, split, fix, budget)


def check_submission(folder, rows, live, ticket, edits, split, fix, budget):
    with transaction(folder, live) as db:
        _, mods, size = lookup(db, ticket)
        lines = assigned_lines(db, ticket)
        if lines and (not isinstance(edits, dict) or not edits or edits.keys() - set(map(str, lines))):
            raise ValueError("Edit only the original proof lines assigned to this ticket")
        changes = {mods[0]: edits} if size == 1 else edits
        if not isinstance(changes, dict) or not changes or changes.keys() - set(mods):
            raise ValueError("For a group, map assigned module names to line-by-line edits")
        prior = snapshot(db, changes)
    for mod in changes:
        if mod not in prior:
            prior[mod] = checked(folder, rows[mod])
    with TemporaryDirectory() as tmp:
        source, dest = Path(tmp) / "prior", Path(tmp) / "checked"
        write_report(source, prior, live)
        answer = trial.run(source, changes, dest, split=split, fix=fix, budget=budget)
        results = {r["module"]: checked(dest, r) for r in brief.read(dest / "summary.json")["modules"]}
    if results.keys() != changes.keys():
        raise ValueError("Incomplete group response")
    for mod, result in results.items():
        row = result["row"]
        if (not prior[mod]["plan"].items() <= result["plan"].items() or
                row["remaining"] > prior[mod]["row"]["remaining"] or row["skipped"]):
            raise ValueError(f"Trial lost previously checked proofs for {mod}")
    who, size = save_results(folder, live, ticket, results)
    receipt = dict(remaining=answer["remaining"], complete=answer["ok"],
                   submitted=answer["submitted"], seconds=answer["seconds"])
    if size == 1:
        receipt["module"] = mods[0]
        if lines:
            receipt["lines"] = lines
    else:
        receipt["modules"] = {m: r["row"]["remaining"] for m, r in results.items()}
    return who, size, receipt


def reserve(db, worker, rows, status, todo, size, limit, folder, share_file):
    """Reserve whole modules or disjoint proof lines while holding the queue transaction."""
    active = {}
    assigned = {}
    for w, mod, key, width, line in db.execute("SELECT * FROM claims ORDER BY rowid"):
        assigned.setdefault(mod, set()).add(line)
        if line:
            active.setdefault(w, dict(module=mod, ticket=key, lines=[]))["lines"].append(line)
        elif width == 1:
            active[w] = dict(module=mod, ticket=key)
        else:
            active.setdefault(w, dict(modules=[], ticket=key))["modules"].append(mod)
    if not worker or worker in active:
        return active
    key = secrets.token_hex(8)
    selected, count = [], 0
    for mod, _ in brief.order(status, todo):
        taken = assigned.get(mod, set())
        if 0 in taken or (taken and not share_file) or (selected and count + rows[mod]["positions"] > limit):
            continue
        if share_file:
            last = snapshot(db, [mod]).get(mod)
            goals = last["goals"] if last else brief.read(folder / Path(*mod.split(".")).with_suffix(".goals.json"))
            if goals["module"] != mod or goals["source_sha256"] != rows[mod]["source_sha256"]:
                raise ValueError(f"Inconsistent proof report for {mod}")
            lines = sorted({q["line"] for q in goals["pending"]} - taken)[:limit]
            if not lines:
                continue
            db.executemany("INSERT INTO claims VALUES(?,?,?,?,?)",
                           [(worker, mod, key, 1, n) for n in lines])
            active[worker] = dict(module=mod, ticket=key, lines=lines)
            return active
        selected.append(mod)
        db.execute("INSERT INTO claims VALUES(?,?,?,?,0)", (worker, mod, key, size))
        count += rows[mod]["positions"]
        if len(selected) == size or count >= limit:
            break
    if selected:
        active[worker] = dict(ticket=key, **({"module": selected[0]} if size == 1 else {"modules": selected}))
    return active


def started(folder):
    stream = folder / "stream.jsonl"
    if (folder / "port.json").is_file():
        return True
    if not stream.is_file():
        return False
    with stream.open("rb") as f:
        return f.readline().endswith(b"\n")


def progress_stamp(folder):
    # Watch the append-only report, final marker and released tickets. Take
    # this stamp before reading the reports so an intervening update wakes us.
    state = []
    for path in ("stream.jsonl", "port.json", "work.sqlite"):
        try:
            st = (folder / path).stat()
            state.append((st.st_size, st.st_mtime_ns))
        except FileNotFoundError:
            state.append(None)
    return state


def changed(folder, stamp, deadline):
    # No SQLite transaction, worker or compiler is held while a client waits.
    while (left := deadline - time.monotonic()) > 0:
        if progress_stamp(folder) != stamp:
            return True
        time.sleep(min(left, 0.25))
    return False


def run(folder, *, worker=None, submit_ticket=None, edits=None, release=None, export=None,
        split=False, fix=False, budget=8000, limit=8, facts=8, offset=0, paper=None, group=1,
        source=False, compact=False, share_file=False, wait=0):
    passages = Passages(paper) if paper else None
    if not 1 <= group <= 64:
        raise ValueError("Use a group size from 1 to 64")
    if limit < 1 or facts < 0 or offset < 0 or worker is not None and not worker.strip():
        raise ValueError("Use a worker name, a positive limit and nonnegative facts and offset")
    if wait < 0 or wait and not (worker or submit_ticket):
        raise ValueError("Use a nonnegative --wait with --worker or --submit")
    receipt = live = None
    deadline = time.monotonic() + wait
    while True:
        stamp = progress_stamp(folder) if wait else None
        if wait and live is None and not submit_ticket and not started(folder):
            if changed(folder, stamp, deadline):
                continue
            raise ValueError("No complete live draft report arrived before --wait expired")
        rows, status, partial = report(folder)
        if live is not None and status["live"] != live:
            raise ValueError("Port session changed")
        live = status["live"]
        if submit_ticket and receipt is None:
            worker, group, receipt = submit(folder, rows, live, submit_ticket, edits, split, fix, budget)
            share_file = "lines" in receipt
            deadline = time.monotonic() + wait
            continue
        with transaction(folder, live) as db:
            if release:
                lookup(db, release)
                db.execute("DELETE FROM claims WHERE ticket=?", (release,))
            # The scan may have announced new modules while this client took its snapshot.
            for mod, data in db.execute("SELECT module, summary FROM latest"):
                if mod in rows:
                    rows[mod] = json.loads(data)
            todo = {m for m, r in rows.items() if not r["complete"] and not r["errors"]
                    and r.get("positions") and not r.get("skipped")}
            if share_file and group != 1:
                raise ValueError("Choose either --share-file or --group for a new assignment")
            active = reserve(db, worker, rows, status, todo, group, limit, folder, share_file)
            if export:
                latest = {m: json.loads(s) for m, s in db.execute("SELECT module, result FROM latest")}
            elif worker in active:
                claim = active[worker]
                modules = [claim["module"]] if "module" in claim else claim["modules"]
                latest = snapshot(db, modules)
        if (not wait or worker in active or not partial or status.get("declaration_errors")
                or not changed(folder, stamp, deadline)):
            break
    if export:
        if not latest or export.exists():
            raise ValueError("Export needs checked work and a fresh output directory")
        export.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=export.parent) as tmp:
            dest = Path(tmp) / "plans"
            summary = write_report(dest, latest, live)
            dest.rename(export)
        return summary
    summary = dict(scope="provisional_work", partial=partial, scanned=len(rows), open_modules=len(todo),
                   open_positions=sum(rows[m]["positions"] for m in todo),
                   inspect=[m for m, r in rows.items() if not r["complete"] and m not in todo],
                   active=len(active))
    if status.get("declaration_errors"):
        summary["inspect"].extend(sorted(status["declaration_errors"]))
        summary["deferred"] = len(status["deferred"])
    if receipt:
        summary["last"] = receipt
    if not worker:
        return dict(summary, assignments=active)
    if worker not in active:
        return dict(summary, worker=worker, assignment=None)
    if any(mod not in rows for mod in modules):
        raise ValueError("A module was assigned while the scan advanced. Request this worker again.")
    same = compact and receipt is not None and set(modules).issubset(
        receipt.get("modules", (receipt.get("module"),)))
    if "lines" in claim:
        same = same and set(claim["lines"]).issubset(receipt.get("lines", ()))
    with TemporaryDirectory() as tmp:
        results = {m: latest[m] if m in latest else checked(folder, rows[m]) for m in modules}
        if "lines" in claim:
            result = results[claim["module"]]
            goals = result["goals"]
            lines = set(claim["lines"])
            pending = [q for q in goals["pending"] if q["line"] in lines]
            if {q["line"] for q in pending} != lines:
                raise ValueError("Refresh the assignment after a concurrent update")
            goals.update(pending=pending, positions=len(pending))
            result["row"]["positions"] = len(pending)
        write_report(Path(tmp), results, live)
        packet = brief.packet(Path(tmp), limit=limit, facts=facts, offset=offset,
                              attempts=True, paper=passages, source=source and not same)
    if compact:
        # A fresh --worker read restores the full packet without another Lean trial.
        # Keep the actual goals, previous proofs and error-specific evidence intact.
        packet["facts"] = [{k: v for k, v in f.items() if k != "signature"} for f in packet["facts"]]
        packet["fact_names_only"] = True
        if same:
            packet["same_modules"] = True
            if "paper" in packet:
                packet["paper"]["excerpts"] = {}
    return dict(summary, worker=worker, assignment=claim, packet=packet)


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="One live port output directory shared on this computer")
    op = cli.add_mutually_exclusive_group(required=True)
    op.add_argument("--worker", help="Stable local writer name. Returns current or next available module.")
    op.add_argument("--submit", dest="submit_ticket", help="Current ticket. Supply a line-to-proof object on stdin.")
    op.add_argument("--release", help="Release a ticket while retaining checked progress")
    op.add_argument("--export", type=Path, help="New report with all submitted modules for finish or port")
    op.add_argument("--status", action="store_true")
    cli.add_argument("--wait", type=int, default=0, metavar="SECONDS",
                     help="Wait for the next unclaimed task while the live scan is running")
    cli.add_argument("--edits", type=Path, help="Read the submission from this file")
    cli.add_argument("--paper", type=Path, help="Attach original proofs from the paper index")
    cli.add_argument("--group", type=int, default=1, help="Claim up to this many modules on one ticket (1–64)")
    cli.add_argument("--share-file", action="store_true",
                     help="Give each writer up to --limit unclaimed proof lines within one module")
    cli.add_argument("--source", action="store_true", help="Include the draft with original line numbers")
    cli.add_argument("--compact", action="store_true",
                     help="List fact names. Omit repeated source and paper text on same-module retries.")
    cli.add_argument("--limit", type=int, default=8)
    cli.add_argument("--offset", type=int, default=0)
    cli.add_argument("--facts", type=int, default=8)
    cli.add_argument("--split", action="store_true")
    cli.add_argument("--fix", action="store_true")
    cli.add_argument("--budget", type=int, default=8000)
    args = vars(cli.parse_args(argv))
    args.pop("status")
    if args["submit_ticket"]:
        args["edits"] = brief.read(args["edits"]) if args["edits"] else json.load(sys.stdin)
    elif args["edits"]:
        cli.error("Use --edits with --submit")
    try:
        answer = run(**args)
    except sqlite3.Error as e:
        raise ValueError(f"Shared work database: {e}") from e
    print(json.dumps(answer, ensure_ascii=False, separators=(",", ":")))
    return 0
