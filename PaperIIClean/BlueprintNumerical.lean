import PaperIIClean.Examples
import Mathlib

/-! Independent kernel arithmetic for the numerical example, not the
finite field enumeration, geometric trace formula or reduction theorem. -/
namespace PaperIIClean.BlueprintNumerical
theorem n9_multiplicities_sum :
    (40 : ℕ)+36+31+36+20+20+36+31+36 = 17^2-3 := by decide

theorem n9_trace_reduction {K : Type*} [CommRing K] (w : K)
    (h : w^3 - 3*w = -1) :
    -40-36*w-31*(w^2-2)-36*(w^3-3*w)-20*(w^4-4*w^2+2)
    = 18-16*w-11*w^2 := by
  have h4 : w^4 = 3*w^2-w := by
    linear_combination w*h
  have h3 : w^3 = 3*w-1 := by linear_combination h
  rw [h4,h3]
  ring

theorem n25_twin_depths :
    ((5 : ℚ)-4+1/10)/2 = 11/20 ∧
    ((5 : ℚ)-4+1/2)/2 = 3/4 := by norm_num

theorem n25_discriminant_identity :
    (25 : ℤ)^25*((4*5^5-2)^2-4)^12 = 2^72*5^110*11^12*71^12 := by norm_num

theorem ternary_strict_bound (e : ℚ) (he : 0 < e) : 1 < (2+e)/2 := by linarith

end PaperIIClean.BlueprintNumerical
#print axioms PaperIIClean.BlueprintNumerical.n9_multiplicities_sum
#print axioms PaperIIClean.BlueprintNumerical.n9_trace_reduction
#print axioms PaperIIClean.BlueprintNumerical.n25_twin_depths
#print axioms PaperIIClean.BlueprintNumerical.n25_discriminant_identity
#print axioms PaperIIClean.BlueprintNumerical.ternary_strict_bound
