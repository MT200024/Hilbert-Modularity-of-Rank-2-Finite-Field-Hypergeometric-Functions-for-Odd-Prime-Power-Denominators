import PaperIIClean.Correspondence5
import Mathlib.FieldTheory.Finite.Basic

/-! Actual finite-field power map into roots of unity and its lift to
a multiplicative character. The inverse of reduction on roots of unity
is represented by a multiplicative equivalence; its construction from
the specified prime and embedding is still a separate obligation.
No GPRV geometric trace is asserted by this file. -/
namespace PaperIIClean.Manuscript.ResidueCharacter
noncomputable section
variable (F E : Type*) [Field F] [Fintype F] [Fintype Fˣ] [Field E]

/-- The canonical residue power map, taking values in the actual
subgroup of N-th roots of unity. -/
def residuePower (N : ℕ) (hN : N ∣ Fintype.card Fˣ) :
    Fˣ →* rootsOfUnity N F where
  toFun x := ⟨x ^ (Fintype.card Fˣ / N), by
    apply (mem_rootsOfUnity N _).mpr
    rw [← pow_mul, Nat.div_mul_cancel hN]
    exact pow_card_eq_one x⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    exact mul_pow x y _

theorem residuePower_coe (N : ℕ) (hN : N ∣ Fintype.card Fˣ) (x : Fˣ) :
    ((residuePower F N hN x : rootsOfUnity N F) : Fˣ) =
      x ^ (Fintype.card Fˣ / N) := rfl

/-- Extend the lifted power character by zero at zero using Mathlib's
actual multiplicative-character type. -/
def liftedResidueCharacter (N : ℕ) (hN : N ∣ Fintype.card Fˣ)
    (red : rootsOfUnity N E ≃* rootsOfUnity N F) : MulChar F E :=
  MulChar.ofUnitHom ((rootsOfUnity N E).subtype.comp
    (red.symm.toMonoidHom.comp (residuePower F N hN)))

theorem lifted_character_on_units (N : ℕ) (hN : N ∣ Fintype.card Fˣ)
    (red : rootsOfUnity N E ≃* rootsOfUnity N F) (x : Fˣ) :
    liftedResidueCharacter F E N hN red (x : F) =
      (((red.symm (residuePower F N hN x) : rootsOfUnity N E) : Eˣ) : E) := by
  unfold liftedResidueCharacter
  rw [MulChar.ofUnitHom_coe]
  rfl

theorem unique_lifted_root (N : ℕ) (hN : N ∣ Fintype.card Fˣ)
    (red : rootsOfUnity N E ≃* rootsOfUnity N F) (x : Fˣ)
    (y : rootsOfUnity N E) :
    red y = residuePower F N hN x ↔
      y = red.symm (residuePower F N hN x) := by
  constructor
  · intro h
    apply red.injective
    rw [h, red.apply_symm_apply]
  · intro h
    rw [h, red.apply_symm_apply]

end
end PaperIIClean.Manuscript.ResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.residuePower
#print axioms PaperIIClean.Manuscript.ResidueCharacter.liftedResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.lifted_character_on_units
#print axioms PaperIIClean.Manuscript.ResidueCharacter.unique_lifted_root
