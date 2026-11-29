"""Local, read-only manuscript inventory and mapping audit."""
import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
import io
import json
from pathlib import Path
import sys

from manuscript_guard import Snapshot
from manuscript_reader import extract


def compare(source, mapping):
    statements, extra = extract(source)
    reader = csv.DictReader(io.StringIO(mapping), delimiter="\t")
    if not {"type", "label", "manuscript_line"}.issubset(reader.fieldnames or []):
        raise ValueError("Invalid mapping header")
    rows = list(reader)
    indexed = {}
    issues = []
    for row in rows:
        label = row["label"]
        if not label or label in indexed:
            raise ValueError("Missing or duplicate mapping label: " + str(label))
        indexed[label] = row
    found = Counter(label for s in statements for label in s["labels"])
    for label, count in found.items():
        if count > 1:
            issues.append({"kind": "duplicate_source_label", "label": label})
    for s in statements:
        s["semantic_status"] = "not_certified"
        if len(s["labels"]) != 1:
            issues.append({"kind": "missing_or_multiple_statement_labels",
                           "line": s["line"], "labels": s["labels"]})
            continue
        label = s["labels"][0]
        row = indexed.get(label)
        s["prior_mapping"] = row
        if row is None:
            issues.append({"kind": "unmapped_statement", "label": label})
            continue
        if row["type"] != s["kind"]:
            issues.append({"kind": "kind_mismatch", "label": label})
        if int(row["manuscript_line"]) != s["line"]:
            issues.append({"kind": "line_mismatch", "label": label,
                           "expected": int(row["manuscript_line"]), "actual": s["line"]})
    for label in indexed.keys() - found.keys():
        issues.append({"kind": "mapping_label_not_found", "label": label})
    return {"counts": dict(Counter(s["kind"] for s in statements)),
            "statement_count": len(statements), "mapping_count": len(rows),
            "extra_environment_counts": dict(Counter(s["kind"] for s in extra)),
            "issues": issues, "statements": statements,
            "semantic_alignment_certified": False,
            "mathematical_correctness_certified": False,
            "limitations": ["Literal single-file inventory only; macros not expanded.",
                            "Prior mapping is historical evidence, not current proof verification.",
                            "No mathematical equivalence or Lean axiom checks performed."]}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--manuscript", required=True, type=Path)
    p.add_argument("--mapping", required=True, type=Path)
    p.add_argument("--expected-sha256")
    p.add_argument("--out", type=Path, default=Path("manuscript-audit-reports"))
    args = p.parse_args()
    try:
        source = Snapshot.read(args.manuscript)
        mapping = Snapshot.read(args.mapping)
        source.require_expected(args.expected_sha256)
        report = compare(source.data.decode("utf-8-sig"), mapping.data.decode("utf-8-sig"))
        report.update(manuscript_sha256=source.digest, mapping_sha256=mapping.digest,
                      expected_hash_checked=args.expected_sha256 is not None)
        source.require_unchanged()
        mapping.require_unchanged()
        # Exclusive new JSON file only; never overwrite an existing file.
        args.out.mkdir(parents=True, exist_ok=True)
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
        dest = args.out / ("inventory-" + stamp + ".json")
        with dest.open("x", encoding="utf-8") as f:
            json.dump(report, f, ensure_ascii=False, indent=2)
        source.require_unchanged()
        mapping.require_unchanged()
        print(json.dumps({"report": str(dest), "statement_count": report["statement_count"],
                          "mapping_count": report["mapping_count"], "issues": len(report["issues"]),
                          "manuscript_sha256": source.digest,
                          "semantic_alignment_certified": False}))
        return 2 if report["issues"] else 0
    except (OSError, ValueError, csv.Error) as e:
        print("Manuscript audit stopped safely: " + str(e), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
