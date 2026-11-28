import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
Elementary algebra underlying the quadratic residual-character analysis.
This does NOT prove `thm:intro-residual`, since that requires a genuine
residual Galois representation and an identification of characters.
-/
namespace PaperIIClean

/-- Any element of a field with square one equals one of the two signs. -/
theorem square_one_sign
    {F : Type*} [Field F] (δ : F) (h : δ ^ 2 = 1) :
    δ = 1 ∨ δ = -1 := by
  have hprod : (δ - 1) * (δ + 1) = 0 := by
    calc
      (δ - 1) * (δ + 1) = δ ^ 2 - 1 := by ring
      _ = 0 := by rw [h]; ring
  rcases mul_eq_zero.mp hprod with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)

end PaperIIClean
