"""Local, advisory proof history. Never treat a recorded trial as a proof."""
from __future__ import annotations

import argparse
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
import re
import sqlite3
import time


def digest(text):
    return sha256(text.encode()).hexdigest()


def dbpath():
    return Path(".lake/leansprint/progress.sqlite3")


def classify(text):
    s = text.lower()
    if (re.search(r"proved that the proposition\b[\s\S]*?\bis false\b", s)
            or "counterexample found" in s or "decision procedure evaluated to false" in s):
        return "statement"
    for category, hints in (
        ("resource", ("heartbeat", "maximum recursion", "timed out", "timeout")),
        ("instance", ("failed to synthesize", "typeclass", "type class", "instance is stuck")),
        ("library", ("unknown identifier", "unknown constant", "invalid field", "unknown tactic")),
        ("rewrite", ("rewrite", "did not find instance", "simp made no progress")),
        ("type", ("type mismatch", "application mismatch", "function expected", "invalid argument")),
        ("arithmetic", ("linarith", "omega", "ring failed", "norm_num")),
    ):
        if any(h in s for h in hints):
            return category
    return "open"


ADVICE = {
    "resource": "Profile the current declaration, split an expensive subgoal and give intermediate terms explicit types.",
    "instance": "Inspect the missing instance and binder types. Check coercions and implicit arguments before adding hypotheses.",
    "library": "Look up the missing name and its defining import. Check the full signature in the intended namespace.",
    "rewrite": "Compare both sides with the exact target. Isolate the missing equality or rewrite under the binder.",
    "type": "Compare the expected and inferred types, including quantifier order and coercions. Test a typed intermediate lemma.",
    "arithmetic": "Write the missing bound or sign condition as a separate lemma. Test boundary cases before a stronger solver.",
    "statement": "Check the source and verify the proposed counterexample. Preserve the stated theorem.",
    "premise": "Try to derive the suspected premise from the original hypotheses. Record where the proof uses it.",
    "open": "Separate the first remaining implication. Try a witness, a stronger induction hypothesis or a helper lemma.",
}


def notes(approach=None, need=None):
    """These short annotations describe the user's plan, never a verified fact."""
    result = {}
    for field, value in (("approach", approach), ("need", need)):
        if value is None:
            continue
        if (not isinstance(value, str) or not 0 < len(value.strip()) <= 300
                or "\n" in value or "\r" in value or len(value.splitlines()) != 1):
            raise ValueError("Provide a short single-line argument or missing premise")
        result[field] = value.strip()
    return result


def observe(module, target, context, goal, attempts, *, approach=None, need=None):
    """Persist distinct observations per snapshot under a stable user-chosen name."""
    if not isinstance(target, str) or not 0 < len(target.strip()) <= 256:
        raise ValueError("Provide a short, stable target name")
    if not attempts:
        raise ValueError("Provide at least one attempt")
    annotation = notes(approach, need)
    key = digest(json.dumps([module, target, context, goal], ensure_ascii=False))
    path = dbpath()
    path.parent.mkdir(parents=True, exist_ok=True)
    with closing(sqlite3.connect(path, timeout=10)) as db, db:
        db.execute("""CREATE TABLE IF NOT EXISTS trials(
            id INTEGER PRIMARY KEY, module TEXT, target TEXT, snapshot TEXT,
            stamp REAL, goal TEXT, batch TEXT, outcome TEXT, category TEXT, evidence TEXT,
            UNIQUE(snapshot,batch))""")
        db.execute("BEGIN IMMEDIATE")
        prior = db.execute("SELECT snapshot FROM trials WHERE module=? AND target=? ORDER BY id DESC LIMIT 1",
                           (module, target)).fetchone()
        outcome = "candidate" if any(a["status"] == "solved" for a in attempts) else "open"
        details = "\n".join(t["detail"] for t in attempts)
        category = classify(details)
        if category == "open" and need and outcome == "open":
            category = "premise"
        if category == "library":
            from premises import Catalog
            annotation["lookup"] = Catalog.missing(details)
        batch = digest(json.dumps(sorted(set((a["tactic"], a["status"], digest(a["detail"])) for a in attempts))))
        evidence = [dict(tactic=t["tactic"][:400], status=t["status"], detail=t["detail"][:800])
                    for t in attempts]
        evidence[0].update(annotation)
        inserted = db.execute("INSERT OR IGNORE INTO trials VALUES(NULL,?,?,?,?,?,?,?,?,?)",
                              (module, target, key, time.time(), goal[:5000], batch, outcome,
                               category, json.dumps(evidence, ensure_ascii=False))).rowcount
        if not inserted and annotation:
            # A note on the same diagnostic updates the record without counting
            # a second run or turning a label into evidence for a new attempt.
            prior_evidence = db.execute("SELECT evidence FROM trials WHERE snapshot=? AND batch=?",
                                        (key, batch)).fetchone()[0]
            saved = json.loads(prior_evidence)
            saved[0].update(annotation)
            db.execute("UPDATE trials SET category=?,evidence=? WHERE snapshot=? AND batch=?",
                       (category, json.dumps(saved, ensure_ascii=False), key, batch))
        rows = db.execute("SELECT outcome,category,evidence FROM trials WHERE snapshot=? ORDER BY id DESC LIMIT 12",
                          (key,)).fetchall()
        db.execute("DELETE FROM trials WHERE id <= (SELECT id FROM trials ORDER BY id DESC LIMIT 1 OFFSET 2000)")
    prior_actions = []
    for _, _, data in rows:
        prior_actions.extend(d["tactic"] for d in json.loads(data) if d["status"] != "solved")
    failures = 0
    arguments, needs, lookups = [], [], []
    for result, _, data in rows:
        if result != "open":
            break
        failures += 1
        note = json.loads(data)[0]
        if "approach" in note:
            arguments.append(note["approach"])
        if "need" in note:
            needs.append(note["need"])
        lookups.extend(note.get("lookup", []))
    if outcome == "candidate":
        route, advice = "verify", "Apply the candidate and check the entire file, dependencies and axioms."
    elif category == "statement":
        route, advice = "review", ADVICE[category]
    elif failures >= 2 or not inserted:
        route, advice = "replan", ADVICE[category]
        if approach and arguments.count(approach.strip()) >= 2:
            advice = "Change the argument. " + advice
        if failures >= 3:
            advice = "Check the statement against the source, look for a small counterexample, and isolate the missing premise. Preserve the original target."
    else:
        route, advice = "inspect", ADVICE[category]
    return dict(target=target, snapshot=key, context_changed=bool(prior and prior[0] != key),
                repeated=not inserted, failed_batches=failures, category=category,
                route=route, next_step=advice, avoid=list(dict.fromkeys(prior_actions))[:24],
                failed_approaches=list(dict.fromkeys(arguments)), suspected_premises=list(dict.fromkeys(needs)),
                unresolved_names=list(dict.fromkeys(lookups))[:12])


def history(module, target, limit=6):
    if type(limit) is not int or not 1 <= limit <= 25:
        raise ValueError("Choose 1–25 recent batches")
    if not dbpath().exists():
        return []
    with closing(sqlite3.connect(dbpath().resolve().as_uri()+"?mode=ro", uri=True)) as db:
        rows = db.execute("""SELECT snapshot,stamp,goal,outcome,category,evidence
                             FROM trials WHERE module=? AND target=? ORDER BY id DESC LIMIT ?""",
                          (module, target, limit)).fetchall()
    return [dict(snapshot=k, timestamp=s, goal=g, outcome=o, category=c, evidence=json.loads(e))
            for k, s, g, o, c, e in rows]


def alternatives(goal, seen):
    """Choose different, bounded trials. The final integrated proof is checked separately."""
    conclusion = goal.rpartition("⊢")[2].strip() or goal
    group = []
    if conclusion.startswith(("∀", "¬")) or " → " in conclusion:
        group.extend(["intro", "intro h; exact h"])
    if "∧" in conclusion or "↔" in conclusion:
        group.extend(["constructor", "constructor <;> assumption"])
    if re.search("[≤≥<>]| = ", conclusion):
        group.extend(["rfl", "omega", "simp_all", "linarith", "ring"])
    if "∈" in conclusion:
        group.extend(["simp_all", "aesop"])
    group.extend(["assumption", "rfl", "simp_all", "decide", "exact?"])
    return [s for s in dict.fromkeys(group) if s not in seen][:4]


def guide(args, result, context, probe_again):
    """Observe one batch and optionally try one new family in the same captured Lean state."""
    if not result.get("goal") or not result.get("trials"):
        return result
    def log(codes, trials, *, annotated=False):
        attempts = [dict(tactic=c, status=t["status"], detail=t.get("detail", ""))
                    for c, t in zip(codes, trials, strict=True)]
        note = notes(args.get("approach"), args.get("need")) if annotated else {}
        return observe(args["modules"][0], args["track"], context, result["goal"], attempts, **note)

    first = log(args["tactics"], result["trials"], annotated=True)
    result["progress"] = first
    if (first["route"] == "replan" and args.get("pivot") and first["failed_batches"] < 3
            and not first["suspected_premises"] and first["category"] not in ("library", "instance")):
        options = alternatives(result["goal"], set(first["avoid"]) | set(args["tactics"]))
        if options:
            extra = probe_again(options)
            if "error" not in extra and extra.get("goal") == result["goal"]:
                result["pivot"] = dict(tactics=options, trials=extra["trials"],
                                       trial_runs=extra["trial_runs"], progress=log(options, extra["trials"]))
    return result


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module")
    parser.add_argument("target")
    parser.add_argument("--limit", type=int, default=6)
    args = parser.parse_args(argv)
    print(json.dumps(dict(scope="historical_evidence", batches=history(
        args.module, args.target, args.limit)), ensure_ascii=False))
    return 0
