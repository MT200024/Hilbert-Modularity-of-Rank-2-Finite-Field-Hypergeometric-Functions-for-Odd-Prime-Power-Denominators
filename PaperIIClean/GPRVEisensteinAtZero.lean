import PaperIIClean.GPRVEulerGeometry
import Mathlib.Algebra.Polynomial.Div

/-!
# Paper II — Step 7: the x-adic Eisenstein hypotheses

For the Euler cover, set

  f(x) = x * (1 - ξ*x),   g(x) = 1-x,
  P(U) = g(x)*U^N - f(x).

We prove that the numerator has an x-factor but no x^2-factor,
and that the denominator is not divisible by x. These are genuine,
proved local ingredients of Eisenstein's criterion at x=0.

This does NOT prove that P is irreducible, and does NOT complete
GPRV Lemma 8.5 or the manuscript lemma lem:GPRV-applicability.
-/

namespace PaperIIClean

open Polynomial

/-- The coefficient of x in the Euler numerator is exactly 1. -/
theorem eulerCoverNumerator_coeff_one (K : Type*) [Field K] (ξ : K) :
    (eulerCoverNumerator K ξ).coeff 1 = 1 := by
  simp [eulerCoverNumerator]

/-- The Euler numerator is divisible by x. -/
theorem eulerCoverNumerator_X_dvd (K : Type*) [Field K] (ξ : K) :
    (X : Polynomial K) ∣ eulerCoverNumerator K ξ := by
  change (X : Polynomial K) ∣ X * (1 - C ξ * X)
  exact ⟨1 - C ξ * X, rfl⟩

/-- The Euler numerator has a simple zero at x = 0 (not a double zero). -/
theorem eulerCoverNumerator_X_sq_not_dvd
    (K : Type*) [Field K] (ξ : K) :
    ¬ (X : Polynomial K) ^ 2 ∣ eulerCoverNumerator K ξ := by
  intro h
  have hz : (eulerCoverNumerator K ξ).coeff 1 = 0 :=
    (Polynomial.X_pow_dvd_iff.mp h) 1 (by decide)
  have hone : (eulerCoverNumerator K ξ).coeff 1 = 1 :=
    eulerCoverNumerator_coeff_one K ξ
  exact one_ne_zero (hone.symm.trans hz)

/-- x does not divide the Euler denominator 1-x. -/
theorem eulerCoverDenominator_X_not_dvd (K : Type*) [Field K] :
    ¬ (X : Polynomial K) ∣ eulerCoverDenominator K := by
  intro h
  have hz : (eulerCoverDenominator K).coeff 0 = 0 :=
    Polynomial.X_dvd_iff.mp h
  have heval : (eulerCoverDenominator K).eval (0 : K) = 0 := by
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using hz
  rw [eulerCoverDenominator_at_zero] at heval
  exact one_ne_zero heval

end PaperIIClean
