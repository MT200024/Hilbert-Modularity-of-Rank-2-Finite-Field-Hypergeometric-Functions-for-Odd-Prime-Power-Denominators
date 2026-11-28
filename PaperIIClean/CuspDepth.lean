import PaperIIClean.Parameters

/-!
# Paper II — *actual* p-adic cusp-depth hypothesis
The valuations are `padicValRat`; they are not arbitrary integer placeholders.
The main theorem is not asserted in this module.
-/

namespace PaperIIClean

/-- The alternatives in `thm:intro-finitefield`, for the actual rational value ξ. -/
def DeepCusp (d : Parameters) : Prop :=
  (5 ≤ d.p ∧
    (2 * (d.a : ℤ) + 1 ≤ padicValRat d.p d.ξ ∨
     2 * (d.a : ℤ) + 1 ≤ padicValRat d.p (1 - d.ξ))) ∨
  (d.p = 3 ∧ 2 ≤ d.a ∧
    (2 * (d.a : ℤ) + 2 ≤ padicValRat d.p d.ξ ∨
     2 * (d.a : ℤ) + 2 ≤ padicValRat d.p (1 - d.ξ)))

/-- Rephrase the definition without changing its strength. -/
theorem deepCusp_iff (d : Parameters) :
    DeepCusp d ↔
      (5 ≤ d.p ∧
        (2 * (d.a : ℤ) + 1 ≤ padicValRat d.p d.ξ ∨
         2 * (d.a : ℤ) + 1 ≤ padicValRat d.p (1 - d.ξ))) ∨
      (d.p = 3 ∧ 2 ≤ d.a ∧
        (2 * (d.a : ℤ) + 2 ≤ padicValRat d.p d.ξ ∨
         2 * (d.a : ℤ) + 2 ≤ padicValRat d.p (1 - d.ξ))) := by
  rfl

end PaperIIClean
