import PaperIIClean.GPRVEulerGCD
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Paper II: the Euler-cover equation and its local behaviour at x = 0

The Euler curve in the manuscript is

  U^N = x * (1 - ξ * x) / (1 - x).

After clearing denominators, this becomes

  (1 - x) * U^N - x * (1 - ξ * x) = 0.

We regard this as a polynomial in U with coefficients in K[x].
The small lemmas below record that x = 0 is a simple zero of the
right-hand rational function: its numerator has an explicit factor x,
and the remaining numerator factor and denominator both take value 1
at x = 0. These are the local facts needed for an Eisenstein argument.

THIS MODULE DOES NOT PROVE GEOMETRIC IRREDUCIBILITY.
It contains no sorry, admit, or new axiom declarations.
-/

namespace PaperIIClean

open Polynomial

/-- Numerator of the rational function defining the Euler cover. -/
noncomputable def eulerCoverNumerator (K : Type*) [Field K] (ξ : K) : Polynomial K :=
  X * (1 - C ξ * X)

/-- Denominator of the rational function defining the Euler cover. -/
noncomputable def eulerCoverDenominator (K : Type*) [Field K] : Polynomial K :=
  1 - X

/-- The Euler equation, as a polynomial in U over the ring K[x]. -/
noncomputable def eulerCoverEquation (K : Type*) [Field K] (N : ℕ) (ξ : K) :
    Polynomial (Polynomial K) :=
  C (eulerCoverDenominator K) * X ^ N - C (eulerCoverNumerator K ξ)

/-- The Euler numerator vanishes at x = 0. -/
theorem eulerCoverNumerator_at_zero (K : Type*) [Field K] (ξ : K) :
    eval (0 : K) (eulerCoverNumerator K ξ) = 0 := by
  simp [eulerCoverNumerator]

/-- The cofactor after removing x from the numerator is a unit at x = 0. -/
theorem eulerCoverNumeratorCofactor_at_zero (K : Type*) [Field K] (ξ : K) :
    eval (0 : K) (1 - C ξ * X : Polynomial K) = 1 := by
  simp

/-- The denominator is also a unit at x = 0. -/
theorem eulerCoverDenominator_at_zero (K : Type*) [Field K] :
    eval (0 : K) (eulerCoverDenominator K) = 1 := by
  simp [eulerCoverDenominator]

end PaperIIClean
