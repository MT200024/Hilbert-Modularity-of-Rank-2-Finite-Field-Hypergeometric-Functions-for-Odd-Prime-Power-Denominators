import PaperIIClean.GPRVEisensteinAtZero
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Paper II, Step 8: reduce Euler-cover irreducibility to a power obstruction

The manuscript's Euler cover has the equation

  U^(p^a) = x*(1 - ξ*x)/(1 - x).

This file defines its right-hand side in the rational function field `RatFunc K`,
then applies Mathlib's odd-prime-power binomial irreducibility criterion.

**Important:** The requirement that this rational function is *not* a p-th power
is a genuine, still-unproved hypothesis in this file. Consequently, the results
here are CONDITIONAL reductions and do not yet establish geometric
irreducibility or GPRV condition (Irr).

No `sorry`, `admit`, or new axiom declarations occur in this file.
-/

namespace PaperIIClean

open Polynomial

/-- The numerator `x(1 - ξx)` and denominator `1-x` define a rational
function over any field of constants. -/
noncomputable def eulerRadicand (K : Type*) [Field K] (ξ : K) : RatFunc K :=
  RatFunc.mk (eulerCoverNumerator K ξ) (eulerCoverDenominator K)

/-- The monic Euler-cover polynomial over the function field `K(x)`. -/
noncomputable def eulerKummerPolynomial
    (K : Type*) [Field K] (p a : ℕ) (ξ : K) : Polynomial (RatFunc K) :=
  X ^ (p ^ a) - C (eulerRadicand K ξ)

/-- The original Euler-cover denominator is not the zero polynomial. -/
theorem eulerCoverDenominator_ne_zero (K : Type*) [Field K] :
    eulerCoverDenominator K ≠ 0 := by
  intro hz
  apply eulerCoverDenominator_X_not_dvd K
  rw [hz]
  exact dvd_zero _

/-- For an odd prime `p` and positive exponent `a`, irreducibility of the
Euler binomial over `K(x)` is equivalent to the radicand not being a p-th power.
This is a reduction, NOT a proof of the non-power property. -/
theorem eulerKummer_irreducible_iff_nonpower
    (K : Type*) [Field K] (p a : ℕ) (ξ : K)
    (hp : p.Prime) (hpOdd : p ≠ 2) (ha : a ≠ 0) :
    Irreducible (eulerKummerPolynomial K p a ξ) ↔
      ∀ b : RatFunc K, b ^ p ≠ eulerRadicand K ξ := by
  unfold eulerKummerPolynomial
  exact X_pow_sub_C_irreducible_iff_of_prime_pow_of_ne_two hp hpOdd ha

/-- Once the non-power assertion is proved, irreducibility follows
for any exponent `a`. The non-power assertion is an explicit hypothesis. -/
theorem eulerKummer_irreducible_of_nonpower
    (K : Type*) [Field K] (p a : ℕ) (ξ : K)
    (hp : p.Prime) (hpOdd : p ≠ 2)
    (hNonpower : ∀ b : RatFunc K, b ^ p ≠ eulerRadicand K ξ) :
    Irreducible (eulerKummerPolynomial K p a ξ) := by
  unfold eulerKummerPolynomial
  exact X_pow_sub_C_irreducible_of_prime_pow_of_ne_two hp hpOdd a hNonpower

end PaperIIClean
