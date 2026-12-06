import PaperIIClean.LiftingDeductions45
import PaperIIClean.TrackDAutomorphic48
import PaperIIClean.OrdinaryPrincipalUnits
import PaperIIClean.CyclotomicQuadraticCharacter

/-! #45, #46, #48: algebraic lifting inputs and automorphic
comparison deductions, not an independent Skinner--Wiles theorem. -/
namespace PaperIIClean.NonGeometric.D
theorem weight_two_from_difference (a b k : ℤ)
    (ha : a = 0) (hb : b = -1) (hk : a-b = k-1) : k = 2 := by omega
theorem quadratic_ratio_orderings {k : Type*} [Field k] (d : k)
    (h : d*d = 1) : d ≠ 0 ∧ d⁻¹ = d := by
  have hn : d ≠ 0 := by
    intro hz
    simp [hz] at h
  refine ⟨hn, ?_⟩
  calc
    d⁻¹ = d⁻¹ * 1 := by simp
    _ = d⁻¹ * (d*d) := by rw [h]
    _ = d := by rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
end PaperIIClean.NonGeometric.D
