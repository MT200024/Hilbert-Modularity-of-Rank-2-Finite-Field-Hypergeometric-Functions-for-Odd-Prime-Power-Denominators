import PaperIIClean.CyclotomicFixedField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! The actual symmetric-sum subfield of a cyclotomic extension has index
two. This proves the global degree, not yet the degree of its completion.
No local degree or geometric conclusion is assumed. -/
namespace PaperIIClean.Module44
open NumberField
noncomputable section

variable (N : ℕ) [NeZero N]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {N} ℚ F]

/-- The canonical cyclotomic inversion has order two for N > 2. -/
theorem inversion_order_two (hN : 2 < N) :
    orderOf (Step11.cyclotomicInversion N F) = 2 := by
  let z := IsCyclotomicExtension.zeta N ℚ F
  let c := Step11.cyclotomicInversion N F
  have hz : IsPrimitiveRoot z N := IsCyclotomicExtension.zeta_spec N ℚ F
  have hc : c z = z⁻¹ := IsCyclotomicExtension.fromZetaAut_spec _ _
  have hc2 : c ^ 2 = 1 := by
    apply Step11.cyclotomic_aut_ext hz
    change c (c z) = z
    rw [hc, map_inv₀, hc, inv_inv]
  have hc1 : c ≠ 1 := by
    intro h
    have he : z = z⁻¹ := by
      calc
        z = c z := by rw [h]; rfl
        _ = z⁻¹ := hc
    have hz2 : z ^ 2 = 1 := by
      rw [pow_two, he, inv_mul_cancel₀ (hz.ne_zero (NeZero.ne N))]
    have hd := (hz.pow_eq_one_iff_dvd 2).mp hz2
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact orderOf_eq_prime hc2 hc1

/-- The real-cyclotomic field described by the symmetric generator. -/
def realCyclotomicField : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ ({IsCyclotomicExtension.zeta N ℚ F +
    (IsCyclotomicExtension.zeta N ℚ F)⁻¹} : Set F)

/-- The extension above the actual symmetric-sum subfield is quadratic. -/
theorem real_index_two (hN : 2 < N) :
    Module.finrank (realCyclotomicField N F) F = 2 := by
  unfold realCyclotomicField
  rw [← Step11.cyclotomic_fixedField N F,
    IntermediateField.finrank_fixedField_eq_card]
  classical
  letI : Fintype (F ≃ₐ[ℚ] F) := Fintype.ofFinite _
  letI : Fintype (Subgroup.zpowers (Step11.cyclotomicInversion N F)) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]
  exact inversion_order_two N F hN

/-- Global degree of the real cyclotomic subfield. The unique-place
argument and the equality with the local degree remain to be proved. -/
theorem real_global_degree (hN : 2 < N) :
    Module.finrank ℚ (realCyclotomicField N F) = N.totient / 2 := by
  have h := Module.finrank_mul_finrank ℚ (realCyclotomicField N F) F
  rw [real_index_two N F hN, IsCyclotomicExtension.Rat.finrank N F] at h
  omega

end
end PaperIIClean.Module44
