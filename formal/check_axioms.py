"""Check each publication entry's type and transitive axioms with the pinned Lean."""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify_report(output, expected):
    found = {}
    pattern = r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for name, dependencies in re.findall(pattern, output):
        if name in found:
            raise ValueError(f"Duplicate Lean report for {name}")
        found[name] = {a.strip() for a in dependencies.split(",") if a.strip()}
    if set(found) != set(expected) or not found:
        raise ValueError(f"Missing or unexpected declarations: {sorted(set(expected) ^ set(found))}")
    for name, axioms in found.items():
        if axioms - ALLOWED:
            raise ValueError(f"{name} depends on extra axioms: {sorted(axioms - ALLOWED)}")
    return len(found)


def main():
    entries = json.loads((ROOT / "proofs.json").read_text(encoding="utf-8"))
    expected = [e["proof"] for e in entries]
    if len(set(expected)) != len(expected):
        raise ValueError("Duplicate name in proofs.json")
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    checks = set(re.findall(r"(?m)^example\s*:\s*(\S+)\s*:=\s*@?([\w.]+)[ \t]*$", audit))
    if checks != {(e["statement"], e["proof"]) for e in entries}:
        raise ValueError("Audit.lean and proofs.json disagree on the statement types")
    run = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if run.returncode:
        print(run.stdout, file=sys.stderr)
        return run.returncode
    print(f"Lean checked {verify_report(run.stdout, expected)} declared results.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
