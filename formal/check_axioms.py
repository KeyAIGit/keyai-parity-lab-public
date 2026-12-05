"""Check the four public declarations and their transitive axioms with Lean."""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
THEOREMS = ("invariantCharSpan", "mulCharTrivialIff", "invariantConstOfFull", "invariantFibreCard")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    check = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=ROOT,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(check.stdout, end="")
    if check.returncode:
        return check.returncode
    for name in THEOREMS:
        qualified = re.escape("KeyaiFormal.ProofsOrbitInv." + name)
        match = re.findall(r"(?m)^'" + qualified + r"' depends on axioms:\s*\[([^\]]*)\]", check.stdout)
        if len(match) != 1:
            print("Missing or ambiguous axiom report for " + name, file=sys.stderr)
            return 1
        axioms = {entry.strip() for entry in match[0].split(",") if entry.strip()}
        if axioms - ALLOWED:
            print("Unexpected axioms for " + name + ": " + ", ".join(sorted(axioms - ALLOWED)), file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
