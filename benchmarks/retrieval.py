"""Compare suggested facts at the same cap and at matched lengths on held-out proofs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import brief
from batch import name


def predictions(results, count, excluded=()):
    saved = brief.read(results / "summary.json")
    if not (results / "port.json").is_file() or saved["errors"]:
        raise ValueError("Complete port search without request errors before scoring")
    packet = brief.packet(results, facts=count, limit=max(saved["positions"], 1))
    facts = packet["facts"]
    predictions = []
    for group in packet["modules"]:
        m = group["module"]
        if m in excluded:
            continue
        data = brief.read(results / Path(*m.split(".")).with_suffix(".goals.json"))
        for q, g in zip(data["pending"], group["goals"], strict=True):
            typed = [data["facts"][i]["name"] for i in q.get("facts", [])[:count]]
            assisted = [facts[i]["name"] for i in g["facts"]]
            predictions.append((m, g.get("theorem"), typed, assisted))
    return predictions


def score(predicted, library, lean):
    # No reference artifacts are read until all predictions have been made.
    record = brief.read(library / "inputs.json")
    if record.get("provisional"):
        raise ValueError("Give an official reference build of the complete project")
    mods = list(map(name, record["units"]))
    paths = [library / Path(*m.split(".")).with_suffix(".olean") for m in mods]
    run = subprocess.run([lean, "-j4", "-DwarningAsError=true", "--run", ROOT / "benchmarks/References.lean"],
                         input="".join(str(p) + "\n" for p in paths), capture_output=True,
                         encoding="utf-8", timeout=900)
    if run.returncode:
        raise ValueError((run.stderr + run.stdout)[-1600:])
    seen, refs = Counter(), {}
    needed = {(m, n) for m, n, _, _ in predicted}
    for mod, line in zip(mods, run.stdout.splitlines(), strict=True):
        for key, uses in json.loads(line):
            seen[key] += 1
            if (mod, key) in needed:
                refs[mod, key] = uses
    # Match only unambiguous, non-internal project theorem names.
    return count_hits(predicted, seen, refs)


def count_hits(predicted, seen, refs):
    totals = dict(open_positions=len(predicted), matched=0, eligible=0, typed=0, combined=0, both=0,
                  unequal_lengths=0, typed_matched_length=0, combined_matched_length=0)
    for m, n, typed, combined in predicted:
        if (m, n) not in refs or seen[n] != 1:
            continue
        totals["matched"] += 1
        gold = {s for s in refs[m, n] if seen[s] == 1 and s != n}
        if not gold:
            continue
        totals["eligible"] += 1
        a = not gold.isdisjoint(typed)
        b = not gold.isdisjoint(combined)
        totals["typed"] += int(a)
        totals["combined"] += int(b)
        totals["both"] += int(a and b)
        # A cap can leave one ranker with more suggestions. Also score the
        # same number of suggestions from both lists at each position.
        n_facts = min(len(typed), len(combined))
        totals["unequal_lengths"] += int(len(typed) != len(combined))
        totals["typed_matched_length"] += int(not gold.isdisjoint(typed[:n_facts]))
        totals["combined_matched_length"] += int(not gold.isdisjoint(combined[:n_facts]))
    return totals


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("results", type=Path)
    cli.add_argument("--reference", type=Path, required=True, help="Official unmasked library, with inputs.json")
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--facts", type=int, default=8)
    args = cli.parse_args()
    rows = predictions(args.results, args.facts)
    print(json.dumps(dict(facts=args.facts, **score(rows, args.reference.resolve(), args.lean))))


if __name__ == "__main__":
    main()
