import Weil.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.Unconditional
import Weil.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalFrobeniusIso
import Weil.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow
import Lean

open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 10000

run_cmd do
  let targets : List Name :=
    [`AlgebraicGeometry.SmallEtale.isIso_higherBaseChangeMap_of_smooth,
     `Weil.isIso_rationalFrobenius,
     `Stacks.EtaleCohomology.LAdicSheaf.traceFormula,
     `Stacks.EtaleCohomology.LAdicSheaf.finsum_trace_pow_eq_sum_range_three]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for n in targets do
    let some info := env.find? n | throwError "Missing theorem {n}"
    let axioms ← Lean.collectAxioms n
    let bad := axioms.any (fun a => !allowed.contains a)
    liftIO <| IO.println s!"EXTERNAL_AXIOM_AUDIT {n}: {axioms.toList}"
    if bad || info.isUnsafe then
      throwError "External theorem rejected: {n}"
  liftIO <| IO.println "EXTERNAL_SELECTED_THEOREMS_PASS"
