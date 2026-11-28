import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Paper II — admissible prime-power parameters
Source: Theorem `thm:intro-finitefield` in the accompanying manuscript.

This is an exact *parameter interface*: it is not a proof of Hilbert modularity.
-/

namespace PaperIIClean

/-- The numerical hypotheses of the principal Paper II theorem. -/
structure Parameters where
  p : ℕ
  a : ℕ
  m : ℕ
  ξ : ℚ
  p_prime : p.Prime
  p_ne_two : p ≠ 2
  a_positive : 1 ≤ a
  m_positive : 1 ≤ m
  m_lt_power : m < p ^ a
  m_coprime_p : Nat.Coprime m p
  ξ_ne_zero : ξ ≠ 0
  ξ_ne_one : ξ ≠ 1

/-- Set `N = p^a`, using the actual prime-power integer. -/
def Parameters.N (d : Parameters) : ℕ := d.p ^ d.a

/-- For `0 < m < N`, the rational number `m/N` belongs to `(0,1)`. -/
theorem upper_parameter_in_unit_interval (m N : ℕ)
    (hm : 0 < m) (hmN : m < N) :
    0 < (m : ℚ) / N ∧ (m : ℚ) / N < 1 := by
  have hmQ : (0 : ℚ) < (m : ℚ) := by
    exact_mod_cast hm
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    exact_mod_cast (lt_trans hm hmN)
  have hmNQ : (m : ℚ) < (N : ℚ) := by
    exact_mod_cast hmN
  constructor
  · exact div_pos hmQ hNpos
  · apply (div_lt_iff₀ hNpos).2
    simpa using hmNQ

/-- Apply the preceding result to the actual Paper II numerator and denominator. -/
theorem Parameters.upper_parameter_bounds (d : Parameters) :
    0 < (d.m : ℚ) / d.N ∧ (d.m : ℚ) / d.N < 1 := by
  exact upper_parameter_in_unit_interval d.m d.N d.m_positive d.m_lt_power

end PaperIIClean
