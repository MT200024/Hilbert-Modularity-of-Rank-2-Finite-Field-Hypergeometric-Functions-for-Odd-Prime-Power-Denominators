import PaperIIClean.GPRVGenericity
import PaperIIClean.CyclotomicDescent
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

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

/-! Identify the actual Galois action with the arithmetic stabilizer
of the shifted parameter pair. This is independent of specialization.
The conductor n+2 covers every manuscript conductor N > 2. -/
namespace PaperIIClean.Manuscript.GPRVApplicability
open NumberField
noncomputable section
variable (n : ℕ) (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {n+2} ℚ F]
local instance : NeZero (n+2) := ⟨by omega⟩

theorem inversion_galois_coordinate :
    IsCyclotomicExtension.Rat.galEquivZMod (n+2) F
      (Step11.cyclotomicInversion (n+2) F) = -1 := by
  let e := IsCyclotomicExtension.Rat.galEquivZMod (n+2) F
  let z := IsCyclotomicExtension.zeta (n+2) ℚ F
  have hz : IsPrimitiveRoot z (n+2) :=
    IsCyclotomicExtension.zeta_spec (n+2) ℚ F
  let c := Step11.cyclotomicInversion (n+2) F
  have hc : c z = z⁻¹ := IsCyclotomicExtension.fromZetaAut_spec _ _
  let s := e.symm (-1)
  have hs : e s = -1 := e.apply_symm_apply _
  have hsroot := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
    (n+2) F s hz.pow_eq_one
  change s z = z ^ (e s).val.val at hsroot
  rw [hs] at hsroot
  have hv : (((-1 : (ZMod (n+2))ˣ) : ZMod (n+2))).val = n+1 := by
    change (-1 : ZMod (n+2)).val = n+1
    exact ZMod.val_neg_one (n+1)
  rw [hv] at hsroot
  have hz0 : z ≠ 0 := hz.ne_zero (by omega)
  have hzpow : z^(n+1) = z⁻¹ := by
    apply mul_right_cancel₀ hz0
    rw [← pow_succ, inv_mul_cancel₀ hz0]
    exact hz.pow_eq_one
  have hsc : s = c := Step11.cyclotomic_aut_ext hz (hsroot.trans (hzpow.trans hc.symm))
  change e c = -1
  rw [← hsc]
  exact hs

/-- The inverse image of the arithmetic parameter stabilizer consists
exactly of the identity and the actual cyclotomic inversion. -/
theorem galois_stabilizer_iff (m : (ZMod (n+2))ˣ) (s : F ≃ₐ[ℚ] F) :
    IsCyclotomicExtension.Rat.galEquivZMod (n+2) F s ∈ shiftedTopStabilizer m ↔
      s = 1 ∨ s = Step11.cyclotomicInversion (n+2) F := by
  let e := IsCyclotomicExtension.Rat.galEquivZMod (n+2) F
  let c := Step11.cyclotomicInversion (n+2) F
  have hc : e c = -1 := inversion_galois_coordinate n F
  rw [shiftedTopStabilizer_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (e s = 1 ∨ e s = -1) ↔ s = 1 ∨ s = c
  constructor
  · rintro (h | h)
    · exact Or.inl (e.injective (h.trans e.map_one.symm))
    · exact Or.inr (e.injective (h.trans hc.symm))
  · rintro (h | h)
    · exact Or.inl ((congrArg e h).trans e.map_one)
    · exact Or.inr ((congrArg e h).trans hc)

end
end PaperIIClean.Manuscript.GPRVApplicability
#print axioms PaperIIClean.Manuscript.GPRVApplicability.inversion_galois_coordinate
#print axioms PaperIIClean.Manuscript.GPRVApplicability.galois_stabilizer_iff

/-! Actual subgroup correspondence for arbitrary conductor N >= 2.
The fixed field is that of the arithmetic parameter stabilizer,
not merely the fixed field of an unrelated involution. -/
namespace PaperIIClean.Manuscript.GPRVApplicability
open NumberField
noncomputable section

theorem galois_stabilizer_iff_general (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {N} ℚ F]
    (m : (ZMod N)ˣ) (s : F ≃ₐ[ℚ] F) :
    IsCyclotomicExtension.Rat.galEquivZMod N F s ∈ shiftedTopStabilizer m ↔
      s = 1 ∨ s = Step11.cyclotomicInversion N F := by
  cases N with
  | zero => omega
  | succ N =>
    cases N with
    | zero => omega
    | succ n => exact galois_stabilizer_iff n F m s

theorem galois_stabilizer_fixed_field (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {N} ℚ F]
    (m : (ZMod N)ˣ) :
    ∃ H : Subgroup (F ≃ₐ[ℚ] F),
      (∀ s : F ≃ₐ[ℚ] F, s ∈ H ↔
        IsCyclotomicExtension.Rat.galEquivZMod N F s ∈ shiftedTopStabilizer m) ∧
      IntermediateField.fixedField H =
        IntermediateField.adjoin ℚ
          ({IsCyclotomicExtension.zeta N ℚ F +
            (IsCyclotomicExtension.zeta N ℚ F)⁻¹} : Set F) := by
  let z := IsCyclotomicExtension.zeta N ℚ F
  let c := Step11.cyclotomicInversion N F
  have hz : IsPrimitiveRoot z N := IsCyclotomicExtension.zeta_spec N ℚ F
  have hc : c z = z⁻¹ := IsCyclotomicExtension.fromZetaAut_spec _ _
  refine ⟨Subgroup.zpowers c, ?_, Step11.cyclotomic_fixedField N F⟩
  intro s
  rw [← Module4.symmetric_sum_stabilizer hz c hc]
  change s (z + z⁻¹) = z + z⁻¹ ↔
    IsCyclotomicExtension.Rat.galEquivZMod N F s ∈ shiftedTopStabilizer m
  rw [Module4.fixes_symmetric_sum_iff hz c hc s,
    galois_stabilizer_iff_general N hN F m s]

end
end PaperIIClean.Manuscript.GPRVApplicability
#print axioms PaperIIClean.Manuscript.GPRVApplicability.galois_stabilizer_fixed_field
