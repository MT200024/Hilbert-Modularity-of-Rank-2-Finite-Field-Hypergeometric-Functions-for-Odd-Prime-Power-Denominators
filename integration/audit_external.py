"""Fail closed on missing, unexpected or forbidden transitive axiom evidence."""
import pathlib
import re
import sys

expected = sys.argv[2:] or [
  "Faltings.Jacobian.nonempty_and_existsUnique_iso",
  "Faltings.Jacobian.topologicalKrullDim_eq_genus",
  "Faltings.Jacobian.exists_baseChange",
  "Faltings.schemePullbackClassHom_comp_left",
  "PaperIIExternal.jacobian_exists"
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
log = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
if re.search(r"\b(?:error:|declaration uses `sorry`)", log):
    raise SystemExit("Lean error or sorry diagnostic")
rows = {}
for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
    name, axioms = m.groups()
    if name in rows:
        raise SystemExit("Duplicate audit row: " + name)
    rows[name] = {a.strip() for a in (axioms or "").split(",") if a.strip()}
if set(rows) != set(expected):
    raise SystemExit(f"Unexpected/missing audit rows: {set(rows) ^ set(expected)}")
for name in expected:
    bad = rows[name] - allowed
    if bad:
        raise SystemExit(f"{name}: forbidden axioms {bad}")
    print(f"PASS {name}: {sorted(rows[name])}")
