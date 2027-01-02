#!/usr/bin/env bash
# Each matrix worker starts in its own checkout.
set -euo pipefail
task=$1
src=${2:-.}
mkdir -p reports .lake/build/lib/lean
echo "$GITHUB_SHA" > reports/revision.txt
cat lean-toolchain > reports/toolchain.txt
git -C .lake/packages/mathlib rev-parse HEAD > reports/mathlib.txt

check_module () {
  local mod=$1 count=$2 file="$src/integration/$1.lean"
  local -a names
  mapfile -t names < <(sed -n 's/^#print axioms //p' "$file")
  if [[ ${#names[@]} -ne $count ]]; then
    printf '::error file=%s::Expected %s axiom checks for %s, found %s\n' \
      "$file" "$count" "$mod" "${#names[@]}"
    return 1
  fi
  local -a opts=()
  if [[ "$src" == candidate && ( "$mod" == NormalizedEulerInvolution || "$mod" == Prop15CyclicCharts ) ]]; then
    opts+=(-DmaxHeartbeats=4000000)
  fi
  bash "$src/integration/run_monitored_lean.sh" 20m "reports/$mod" lean "${opts[@]}" \
    -o ".lake/build/lib/lean/$mod.olean" "$file"
  python3 "$src/integration/audit_external.py" "reports/$mod-axioms.log" "${names[@]}" \
    | tee "reports/$mod-audit.txt"
}

if [[ "$task" == probe-* ]]; then
  if [[ "$src" == candidate ]]; then
    grep -qx 'leanprover/lean4:v4.34.0' reports/toolchain.txt
    grep -qx '5ed2965256430c3649e86755f9576b54eca72435' reports/mathlib.txt
  else
    grep -qx 'leanprover/lean4:v4.36.0' reports/toolchain.txt
    grep -qx '6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9' reports/mathlib.txt
  fi
  case "$task" in
    probe-priority16)
      check_module Prop15CharacterProjector 5
      check_module DicksonPrimitiveLabels 4
      check_module DicksonQuotientDescent 3
      check_module Priority16 10 ;;
    probe-priority17)
      check_module Prop15CharacterProjector 5
      check_module DicksonPrimitiveLabels 4
      check_module DicksonQuotientDescent 3
      check_module Priority16 10
      check_module Priority17 17
      check_module Priority17Primitive 7 ;;
    probe-fractions) check_module Prop15Fractions 1 ;;
    probe-primitive)
      check_module Prop15CharacterProjector 5
      check_module DicksonPrimitiveLabels 4
      check_module DicksonQuotientDescent 3
      check_module Prop15PrimitiveDescent 1 ;;
    probe-chart|probe-quotient|probe-priority14|probe-priority15)
      timeout 35m lake build +PaperIIClean.GPRVGeometricIrreducibility:olean +PaperIIClean.DicksonQuadraticCoefficient:olean
      if [[ "$task" == probe-quotient ]]; then
        timeout 55m lake build +PaperIIClean.CompletedCuspParity:olean
      fi
      check_module NormalizedEulerKummerField 11
      if [[ "$task" == probe-priority14 ]]; then check_module Priority14Index 6; fi
      check_module DicksonQuotientFixedField 11
      check_module NormalizedEulerInvolution 47
      if [[ "$task" == probe-priority14 ]]; then
        check_module Priority14 16
      elif [[ "$task" == probe-priority15 ]]; then
        check_module Prop15CyclicTransfer 20
        check_module Prop15FixedTrace 3
        check_module Priority15 12
        check_module Prop15InvariantField 6
      elif [[ "$task" == probe-chart ]]; then
        check_module Prop15CyclicTransfer 20
        check_module Prop15CyclicCharts 19
        check_module Prop15CyclicPresentation 28
        check_module Prop15ChartRank 1
      else
        check_module DicksonEulerCoordinates 5
        check_module DicksonAffineFaithful 5
        check_module Prop15Fractions 1
        check_module Prop15AffineFractions 8
      fi ;;
    *) exit 2 ;;
  esac
  exit 0
fi
if [[ "$task" == legacy ]]; then
  grep -qx 'leanprover/lean4:v4.34.0' reports/toolchain.txt
  grep -qx '5ed2965256430c3649e86755f9576b54eca72435' reports/mathlib.txt
  check_module Prop15Algebra 6
  check_module Prop15CharacterProjector 5
  check_module DicksonPrimitiveLabels 4
  check_module DicksonQuotientDescent 3
  check_module Prop15PrimitiveDescent 1
  exit 0
fi
grep -qx 'leanprover/lean4:v4.36.0' reports/toolchain.txt
grep -qx '6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9' reports/mathlib.txt
if [[ "$task" == characters ]]; then
  check_module Prop15CharacterProjector 5
  check_module DicksonPrimitiveLabels 4
  check_module DicksonQuotientDescent 3
  check_module Prop15PrimitiveDescent 1
  check_module Priority16 10
  check_module Priority17 17
  check_module Priority17Primitive 7
  exit 0
fi
if [[ "$task" == assembly ]]; then
  check_module Prop15LevelComparison 1
  check_module Prop15JointModel 1
  check_module Prop15PrimitiveDimension 6
  exit 0
fi
if [[ "$task" == kernel ]]; then
  check_module Prop15NormKernel 5
  check_module Prop15KernelUnique 1
  exit 0
fi
if [[ "$task" == geometric ]]; then
  check_module Prop15OddPowerIsogeny 1
  exit 0
fi
timeout 30m lake --rehash --fail-fast build +PaperIIClean.GPRVGeometricIrreducibility:olean \
  +PaperIIClean.DicksonQuadraticCoefficient:olean +Mathlib.RingTheory.Algebraic.Integral:olean \
  +Mathlib.RingTheory.AdjoinRoot:olean +Mathlib.FieldTheory.RatFunc.AsPolynomial:olean \
  +Mathlib.FieldTheory.IntermediateField.Adjoin.Basic:olean +Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots:olean \
  2>&1 | tee reports/dependencies.log
check_module NormalizedEulerKummerField 11
check_module DicksonQuotientFixedField 11
check_module NormalizedEulerInvolution 47
case "$task" in
  fixedtrace)
    check_module Prop15CyclicTransfer 20
    check_module Prop15FixedTrace 3
    check_module Priority14Index 6
    check_module Priority14 16
    check_module Prop15InvariantField 6
    check_module Priority15 12 ;;
  model)
    check_module DicksonEulerCoordinates 5
    check_module DicksonAffineFaithful 5
    check_module Prop15OddModel 2
    check_module Prop15AllOdd 2
    check_module Prop15Fractions 1
    check_module Prop15AffineFractions 8 ;;
  charts) check_module Prop15QuotientCharts 5 ;;
  transfer) check_module Prop15CyclicTransfer 20 ;;
  replay)
    check_module Prop15CharacterProjector 5
    check_module DicksonPrimitiveLabels 4
    check_module DicksonQuotientDescent 3
    check_module Prop15PrimitiveDescent 1
    check_module Priority16 10
    check_module Priority17 17
    check_module Priority17Primitive 7
    check_module Prop15CyclicTransfer 20
    check_module Prop15QuotientCharts 5
    check_module Prop15FixedTrace 3
    check_module Priority14Index 6
    check_module Priority14 16
    check_module Prop15InvariantField 6
    check_module Priority15 12 ;;
  *) exit 2 ;;
esac
