import PaperIIClean.ActualBoundary8
import Mathlib.FieldTheory.Separable

/-! The actual affine-line Frobenius fixed-point polynomial is
separable in characteristic p for positive iterations. This proves
simple roots on the affine line; it is not yet the intersection
multiplicity theorem on the smooth proper Euler curve. -/
namespace PaperIIClean.Manuscript.FrobeniusConvention
open Polynomial
variable {k : Type*} [Field k]

theorem frobenius_fixed_polynomial_derivative (n : ℕ)
    (hn : (n : k) = 0) :
    derivative ((X : k[X])^n - X) = -1 := by
  rw [derivative_sub, derivative_X_pow, derivative_X, hn, map_zero, zero_mul, zero_sub]

theorem frobenius_fixed_polynomial_separable (n : ℕ)
    (hn : (n : k) = 0) :
    ((X : k[X])^n - X).Separable := by
  rw [separable_def, frobenius_fixed_polynomial_derivative n hn]
  refine ⟨0, -1, ?_⟩
  simp

theorem prime_power_fixed_polynomial_simple (p : ℕ) [CharP k p]
    (j : ℕ) (hj : j ≠ 0) :
    (((X : k[X])^(p^j) - X).roots).Nodup := by
  have hz : ((p^j : ℕ) : k) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero k p, zero_pow hj]
  exact Polynomial.nodup_roots (frobenius_fixed_polynomial_separable (p^j) hz)

end PaperIIClean.Manuscript.FrobeniusConvention
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.frobenius_fixed_polynomial_derivative
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.frobenius_fixed_polynomial_separable
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.prime_power_fixed_polynomial_simple
