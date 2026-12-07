#!/usr/bin/env bash
# Only Paper II's Mathlib-based geometry is compiled; no external Stacks/Mordell targets.
set -euo pipefail
stage="${1:?stage number required}"
mkdir -p reports
build() {
  lake --rehash --fail-fast build "$@"
}
audit_source() {
  local src="$1" log="$2"
  lake env lean "$src" 2>&1 | tee "$log"
  mapfile -t names < <(sed -n 's/^#print axioms //p' "$src")
  test "${#names[@]}" -gt 0
  python3 integration/audit_external.py "$log" "${names[@]}"
}
case "$stage" in
  1)
    build +PaperIIClean.LocalCyclotomicCompletion:olean
    cat > integration/GeometryValuationAudit.lean <<'LEAN'
import PaperIIClean.LocalCyclotomicCompletion
#print axioms PaperIIClean.Module32.completion_nat_order
#print axioms PaperIIClean.Module32.completion_int_order
#print axioms PaperIIClean.Module32.completion_rat_order
#print axioms PaperIIClean.Module33.completion_ramification_index_eq
#print axioms PaperIIClean.Module33.completion_value_global
#print axioms PaperIIClean.Module33.normalized_order_global
LEAN
    audit_source integration/GeometryValuationAudit.lean reports/valuation-axioms.log
    ;;
  2)
    build +PaperIIClean.AlgebraicClosureClusters:olean
    audit_source PaperIIClean/AlgebraicClosureClusters.lean reports/closure-axioms.log
    ;;
  3)
    build +PaperIIClean.FullBranchClosureParity:olean +PaperIIClean.PadicBaseCompletion:olean +PaperIIClean.CompletionDegreeBound:olean
    audit_source PaperIIClean/FullBranchClosureParity.lean reports/cluster-axioms.log
    ;;
  4|5)
    # The original file is monolithic. Replay exact closed source prefixes
    # without rewriting any declarations or introducing new hypotheses.
    python3 - "$stage" <<'PY'
from pathlib import Path
import sys
src=Path("PaperIIClean/CompletedCuspParity.lean").read_text()
marker={
  "4": "/-! Genus calculation, actual coordinate algebras.",
  "5": "/-! The DDMM arithmetic prerequisites together with the actual",
}[sys.argv[1]]
assert src.count(marker)==1, "source boundary changed"
prefix=src.split(marker,1)[0]
Path("integration/GeometryPrefix.lean").write_text(prefix)
print("Exact prefix lines:",len(prefix.splitlines()))
PY
    audit_source integration/GeometryPrefix.lean "reports/geometry-stage-$stage-axioms.log"
    ;;
  6)
    # Compile the actual unmodified original module; the prefix checks do
    # not substitute for this final replay.
    build +PaperIIClean.CompletedCuspParity:olean
    audit_source PaperIIClean/CompletedCuspParity.lean reports/full-geometry-axioms.log
    ;;
  *) exit 2 ;;
esac
