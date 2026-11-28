import PaperIIClean.GPRVGenericity

/-!
# Paper II: assembly of the arithmetic conditions for GPRV applicability

This module packages previously established, kernel-checked arithmetic results
for the shifted hypergeometric datum `(m/N, -m/N; 0, 0)`.

It does NOT establish GPRV's geometric irreducibility condition `(Irr)` or
the cyclotomic fixed-field equality, and therefore does NOT finish
manuscript lemma `lem:GPRV-applicability`.
-/

namespace PaperIIClean

/-- The *arithmetic* part of the GPRV hypotheses. This is intentionally not
named `GPRVIrr`: the geometric irreducibility theorem is still missing. -/
def Parameters.gprvArithmeticConditions (d : Parameters) : Prop :=
  ((∀ z : ℤ, d.shiftedTopA ≠ (z : ℚ)) ∧
    (∀ z : ℤ, d.shiftedTopB ≠ (z : ℚ))) ∧
  (d.shiftedTopA + d.shiftedTopB = (0 : ℚ)) ∧
  (((0 : ℚ) + 0) = (0 : ℚ)) ∧
  (Nat.lcm ((0 : ℚ) - d.shiftedTopB).den
    (Nat.lcm (d.shiftedTopB - 0).den (d.shiftedTopA - 0).den) = d.N) ∧
  (shiftedTopStabilizer d.mUnit = ({1, -1} : Set ((ZMod d.N)ˣ)))

/-- The previously verified non-overlap, zero-sum, denominator, and
stabilizer calculations together imply the arithmetic conditions. -/
theorem Parameters.gprvArithmeticConditions_proved (d : Parameters) :
    d.gprvArithmeticConditions := by
  unfold Parameters.gprvArithmeticConditions
  refine ⟨d.shiftedTop_nonintegral, ?_, ?_, d.shiftedDifferences_lcm_eq,
    d.shiftedTopStabilizer_eq⟩
  · simp [Parameters.shiftedTopB]
  · simp

end PaperIIClean
