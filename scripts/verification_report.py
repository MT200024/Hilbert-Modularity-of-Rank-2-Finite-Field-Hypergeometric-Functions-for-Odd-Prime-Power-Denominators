"""Fail-closed project axiom audit and machine-readable reports."""
import argparse
import collections
import json
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
REPORTS = ROOT / "reports"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def run(args):
    return subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="strict")

def inventory():
    result = run(["git", "ls-files", "-z", "--", "PaperIIClean"])
    result.check_returncode()
    return sorted(p[:-5].replace("/", ".") for p in result.stdout.split("\0")
                  if p.endswith(".lean"))

def check_imports(modules):
    source = (ROOT / "PaperIIClean.lean").read_text(encoding="utf-8")
    actual = [line.split()[1] for line in source.splitlines()
              if line.startswith("import ")]
    if not modules or sorted(actual) != modules:
        raise RuntimeError("Root imports differ from tracked Lean source inventory")
    print(f"Complete import inventory: {len(modules)} source modules")

def parse(output):
    rows, totals = [], []
    for line in output.splitlines():
        if line.startswith("STRICT_AXIOM_ROW\t"):
            _, module, name, kind, status, safety, ax = line.split("\t")
            axioms = ax.split(",") if ax else []
            valid = not (set(axioms) - ALLOWED) and safety == "safe"
            if status != ("PASS" if valid else "FAIL") or safety not in {"safe", "unsafe"}:
                raise RuntimeError(f"Inconsistent audit row: {name}")
            rows.append(dict(module=module, name=name, kind=kind, status=status,
                             safety=safety, axioms=axioms))
        elif line.startswith("STRICT_AXIOM_TOTAL\t"):
            _, total, failed = line.split("\t")
            totals.append((int(total), int(failed)))
    rejected = sum(row["status"] == "FAIL" for row in rows)
    if not rows or totals != [(len(rows), rejected)]:
        raise RuntimeError("Missing or inconsistent Lean audit totals")
    if len({row["name"] for row in rows}) != len(rows):
        raise RuntimeError("Duplicate declaration in audit")
    return sorted(rows, key=lambda x: (x["module"], x["name"]))

def self_test():
    source = (ROOT / "StrictAxiomAudit.lean").read_text(encoding="utf-8")
    source = source.replace("import PaperIIClean\n", "", 1)
    fixtures = [
        ("""namespace StrictAuditFixture
theorem good : True := True.intro
end StrictAuditFixture
""", {"StrictAuditFixture.good": set()}, True),
        ("""namespace StrictAuditFixture
axiom forbidden : False
theorem fromAxiom : False := forbidden
theorem incomplete : False := by sorry
theorem indirect : False := incomplete
end StrictAuditFixture
""", {"StrictAuditFixture.forbidden": {"StrictAuditFixture.forbidden"},
      "StrictAuditFixture.fromAxiom": {"StrictAuditFixture.forbidden"},
      "StrictAuditFixture.incomplete": {"sorryAx"},
      "StrictAuditFixture.indirect": {"sorryAx"}}, False),
    ]
    with tempfile.TemporaryDirectory(prefix="strict-audit-") as d:
        for i, (fixture, expected, should_pass) in enumerate(fixtures):
            path = pathlib.Path(d) / f"Fixture{i}.lean"
            path.write_text(source.replace("run_cmd do\n", fixture + "\nrun_cmd do\n", 1),
                            encoding="utf-8")
            result = run(["lake", "env", "lean", str(path)])
            print(result.stdout, end="")
            rows = {row["name"]: row for row in parse(result.stdout)}
            if (result.returncode == 0) != should_pass:
                raise RuntimeError("Unexpected self-test exit status")
            for name, axioms in expected.items():
                row = rows[name]
                if not axioms.issubset(row["axioms"]) or row["status"] != ("PASS" if should_pass else "FAIL"):
                    raise RuntimeError(f"Unexpected fixture dependencies: {name}")
    print("Positive, custom axiom, sorryAx, and transitive dependency self-tests passed.")

def report(modules):
    REPORTS.mkdir(exist_ok=True)
    result = run(["lake", "env", "lean", "StrictAxiomAudit.lean"])
    (REPORTS / "axiom_audit.log").write_text(result.stdout, encoding="utf-8")
    print(result.stdout, end="")
    rows = []
    errors = []
    try:
        rows = parse(result.stdout)
        actual = {row["module"] for row in rows}
        missing = set(modules) - actual
        extra = actual - set(modules) - {"PaperIIClean"}
        if missing or extra:
            errors.append(f"Module coverage mismatch: missing={sorted(missing)}, unexpected={sorted(extra)}")
    except (ValueError, RuntimeError) as exc:
        errors.append(str(exc))
    rejected = [row for row in rows if row["status"] == "FAIL"]
    if result.returncode:
        errors.append(f"Lean audit exit code: {result.returncode}")
    if rejected:
        errors.append(f"Rejected declarations: {len(rejected)}")
    counts = collections.Counter(row["kind"] for row in rows)
    commit = run(["git", "rev-parse", "HEAD"])
    commit.check_returncode()
    data = dict(commit=commit.stdout.strip(), status="FAIL" if errors else "PASS",
                scope="Imported kernel constants defined by tracked formalization modules",
                allowed_axioms=sorted(ALLOWED), source_modules=modules,
                declaration_count=len(rows), counts_by_kernel_kind=dict(counts),
                rejected_count=len(rejected), errors=errors, declarations=rows)
    (REPORTS / "axiom_dependencies.json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
    lines = ["# Strict Lean axiom verification", "", f"Commit: `{data['commit']}`",
             "", f"Result: **{data['status']}**", "",
             f"- Source modules: {len(modules)}", f"- Imported kernel declarations audited: {len(rows)}",
             f"- Rejected: {len(rejected)}", "", "## Kernel declaration kinds", ""]
    lines += [f"- {kind}: {count}" for kind, count in sorted(counts.items())]
    lines += ["", "## Errors", ""] + (errors or ["None."])
    lines += ["", "Counts include generated declarations; they are not manuscript theorem counts.",
              "The audit checks imported kernel dependencies, not statement fidelity or completeness of the manuscript."]
    (REPORTS / "VERIFICATION_REPORT.md").write_text("\n".join(lines)+"\n", encoding="utf-8")
    print(f"Strict audit: {data['status']}")
    return int(bool(errors))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-imports", action="store_true")
    args = parser.parse_args()
    modules = inventory()
    check_imports(modules)
    if args.check_imports:
        return 0
    self_test()
    return report(modules)

if __name__ == "__main__":
    sys.exit(main())
