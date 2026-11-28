import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The rational-function calculation for the Euler-curve involution, corresponding
to only an algebraic ingredient of `prop:euler` and `thm:input-gprv`.
It does not establish an automorphism of the smooth proper curve.
-/
namespace PaperIIClean

/-- Affine Euler rational function of the specialization. -/
def eulerRationalFunction (ξ x : ℚ) : ℚ :=
  x * (1 - ξ * x) / (1 - x)

/-- Polynomial identity of the reciprocal substitution. -/
theorem euler_reciprocal_numerator (ξ x : ℚ) :
    (x - 1) * (1 - ξ * x) = (1 - x) * (ξ * x - 1) := by
  ring

/-- The reciprocal involution inverts the defining function away from poles. -/
theorem euler_reciprocal_identity (ξ x : ℚ)
    (hξ : ξ ≠ 0) (hx : x ≠ 0)
    (hx1 : x ≠ 1) (hξx1 : ξ * x ≠ 1) :
    eulerRationalFunction ξ (1 / (ξ * x)) *
      eulerRationalFunction ξ x = 1 := by
  have hprod : ξ * x ≠ 0 := mul_ne_zero hξ hx
  have hden : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hden' : ξ * x - 1 ≠ 0 := sub_ne_zero.mpr hξx1
  unfold eulerRationalFunction
  field_simp [hξ, hx, hprod, hden, hden']
  ring

end PaperIIClean
