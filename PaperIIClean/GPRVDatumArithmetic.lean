import PaperIIClean.GPRVGenericity
import PaperIIClean.CyclotomicDescent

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

/-! Statement-level assembly for lem:GPRV-applicability (LaTeX 534).
The denominator criterion itself and the stabilizer/fixed-field calculation
are proved. The published GPRV implication from the criterion to (Irr)
is not claimed here. -/
namespace PaperIIClean.Manuscript.GPRVApplicability

theorem arithmetic_and_fixed_field (d : Parameters) [NeZero d.N]
    (F : Type*) [Field F] [Algebra ℚ F] [IsCyclotomicExtension {d.N} ℚ F] :
    d.gprvArithmeticConditions ∧
    IntermediateField.fixedField (Subgroup.zpowers (Step11.cyclotomicInversion d.N F)) =
      IntermediateField.adjoin ℚ
        ({IsCyclotomicExtension.zeta d.N ℚ F +
          (IsCyclotomicExtension.zeta d.N ℚ F)⁻¹} : Set F) ∧
    IntermediateField.adjoin ℚ
        ({(IsCyclotomicExtension.zeta d.N ℚ F)^d.m +
          ((IsCyclotomicExtension.zeta d.N ℚ F)^d.m)⁻¹} : Set F) =
      IntermediateField.adjoin ℚ
        ({IsCyclotomicExtension.zeta d.N ℚ F +
          (IsCyclotomicExtension.zeta d.N ℚ F)⁻¹} : Set F) :=
  ⟨d.gprvArithmeticConditions_proved,
    Step11.cyclotomic_fixedField d.N F,
    Module4.canonical_primitive_label_fixedField d.N F d.m d.m_coprime_N⟩

end PaperIIClean.Manuscript.GPRVApplicability
#print axioms PaperIIClean.Manuscript.GPRVApplicability.arithmetic_and_fixed_field
