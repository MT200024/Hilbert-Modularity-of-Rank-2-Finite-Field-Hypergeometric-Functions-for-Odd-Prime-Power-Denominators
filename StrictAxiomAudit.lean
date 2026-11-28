import Lean
import PaperIIClean

open Lean Elab Command

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def auditKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

-- The selection is by defining module, not by declaration namespace.
-- This includes generated and private names present in the imported environment.
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut rejected : Nat := 0
  for (name, info) in env.constants do
    let origin := match env.getModuleIdxFor? name with
      | some idx => (env.header.moduleNames[idx.toNat]!).toString
      | none => if name.toString.startsWith "StrictAuditFixture." then
          "StrictAuditFixture" else ""
    if origin.startsWith "PaperIIClean." || origin == "PaperIIClean" ||
        origin == "StrictAuditFixture" then
      let axioms ← Lean.collectAxioms name
      let bad := axioms.any (fun a => !allowed.contains a)
      let unsafeDecl := info.isUnsafe
      let passed := !bad && !unsafeDecl
      let axString := String.intercalate "," (axioms.toList.map Name.toString)
      let fields := ["STRICT_AXIOM_ROW", origin, name.toString, auditKind info,
        if passed then "PASS" else "FAIL", if unsafeDecl then "unsafe" else "safe",
        axString]
      liftIO <| IO.println (String.intercalate "\t" fields)
      count := count + 1
      if !passed then
        rejected := rejected + 1
  liftIO <| IO.println s!"STRICT_AXIOM_TOTAL\t{count}\t{rejected}"
  if count == 0 then
    throwError "Strict axiom audit found no declarations"
  if rejected != 0 then
    throwError "Strict axiom audit rejected {rejected} declarations"
