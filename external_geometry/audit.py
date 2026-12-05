"""Fail closed on missing, duplicate or unapproved Lean axiom output."""
import pathlib
import re
import sys

source, log = map(pathlib.Path, sys.argv[1:])
expected = re.findall(r"^#print axioms\s+(\S+)\s*$", source.read_text(), re.M)
output = log.read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
if not expected or len(expected) != len(set(expected)):
    sys.exit("Missing or duplicate audit targets")
bad = []
for name in expected:
    pattern = r"'" + re.escape(name) + r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    rows = list(re.finditer(pattern, output))
    if len(rows) != 1:
        bad.append(name + ": missing/duplicate inspection")
        continue
    axioms = {a.strip() for a in (rows[0].group(1) or "").split(",") if a.strip()}
    extra = axioms - allowed
    if extra:
        bad.append(name + ": unapproved " + ", ".join(sorted(extra)))
    else:
        print("EXTERNAL_AXIOM_PASS", name, ",".join(sorted(axioms)))
if bad:
    sys.exit("\n".join(bad))
print(f"Strict audit PASS: {len(expected)} declarations")
