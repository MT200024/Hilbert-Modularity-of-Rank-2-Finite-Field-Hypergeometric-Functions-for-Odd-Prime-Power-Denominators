import PaperIIClean.GPRVApplicability
import Mathlib.Data.Rat.Lemmas
import Lean.Elab.Tactic.Omega


/-!
# Paper II, `lem:GPRV-applicability`: genericity and denominator computations

This file proves two arithmetic ingredients of the manuscript lemma:
* The upper shifted classes `m/N` and `-m/N` have no intersection with
  either zero lower class modulo the integers.
* The three rational differences in GPRV's denominator criterion have
  denominator exactly `N`; their least common multiple is `N`.

This is **not** a completed proof of `lem:GPRV-applicability`:
GPRV's definitions of genericity and (Irr), and the fixed-field comparison,
still need exact formalized interfaces and verified connections.
-/

namespace PaperIIClean

/-- The first GPRV shifted upper parameter, represented as a rational number. -/
def Parameters.shiftedTopA (d : Parameters) : ℚ :=
  (d.m : ℚ) / (d.N : ℚ)

/-- The second GPRV shifted upper parameter. -/
def Parameters.shiftedTopB (d : Parameters) : ℚ :=
  -d.shiftedTopA

/-- A rational strictly between 0 and 1 is not an integer. -/
private theorem noninteger_of_unit_interval {x : ℚ}
    (hx0 : 0 < x) (hx1 : x < 1) (z : ℤ) : x ≠ (z : ℚ) := by
  intro heq
  have hz0 : (0 : ℚ) < (z : ℚ) := by
    rw [← heq]
    exact hx0
  have hz1 : (z : ℚ) < 1 := by
    rw [← heq]
    exact hx1
  have iz0 : (0 : ℤ) < z := by exact_mod_cast hz0
  have iz1 : z < (1 : ℤ) := by exact_mod_cast hz1
  omega

/-- Neither shifted upper parameter is congruent to zero modulo integers.
This is the arithmetic no-upper/lower-overlap assertion for the lower pair `(0,0)`. -/
theorem Parameters.shiftedTop_nonintegral (d : Parameters) :
    (∀ z : ℤ, d.shiftedTopA ≠ (z : ℚ)) ∧
      (∀ z : ℤ, d.shiftedTopB ≠ (z : ℚ)) := by
  have hx : 0 < d.shiftedTopA ∧ d.shiftedTopA < 1 := by
    simpa only [Parameters.shiftedTopA] using d.upper_parameter_bounds
  constructor
  · exact noninteger_of_unit_interval hx.1 hx.2
  · intro z hz
    have hneg : d.shiftedTopA = ((-z : ℤ) : ℚ) := by
      have h := congrArg Neg.neg hz
      simpa only [Parameters.shiftedTopB, neg_neg, Int.cast_neg] using h
    exact (noninteger_of_unit_interval hx.1 hx.2 (-z)) hneg

/-- The rational fraction `m/N` has reduced denominator `N`, since
`m` and `N` are coprime and `N > 0`. -/
theorem Parameters.shiftedTopA_den_eq (d : Parameters) :
    d.shiftedTopA.den = d.N := by
  have hNpos : 0 < d.N := by
    have hmpos : 0 < d.m := lt_of_lt_of_le (by decide : 0 < 1) d.m_positive
    exact lt_trans hmpos d.m_lt_power
  have hNposZ : (0 : ℤ) < (d.N : ℤ) := by exact_mod_cast hNpos
  have hcop : Nat.Coprime (d.m : ℤ).natAbs (d.N : ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using d.m_coprime_N
  have hden : ((((d.m : ℚ) / (d.N : ℚ)).den : ℤ)) = (d.N : ℤ) := by
    simpa only [Int.cast_natCast] using
      (Rat.den_div_eq_of_coprime (a := (d.m : ℤ)) (b := (d.N : ℤ)) hNposZ hcop)
  have hn : ((d.shiftedTopA.den : ℤ)) = (d.N : ℤ) := by
    simpa only [Parameters.shiftedTopA] using hden
  exact_mod_cast hn

/-- The negative shifted parameter has the same reduced denominator. -/
theorem Parameters.shiftedTopB_den_eq (d : Parameters) :
    d.shiftedTopB.den = d.N := by
  simpa only [Parameters.shiftedTopB, Rat.den_neg_eq_den] using
    d.shiftedTopA_den_eq

/-- All three differences in GPRV Lemma 8.5, namely `d-b`, `b-c`, and
`a_HG-d`, have (reduced) denominator `N` for the shifted tuple
`(a_HG,b;c,d) = (m/N,-m/N;0,0)`.
-/
theorem Parameters.shiftedDifferences_den_eq (d : Parameters) :
    ((0 : ℚ) - d.shiftedTopB).den = d.N ∧
    (d.shiftedTopB - 0).den = d.N ∧
    (d.shiftedTopA - 0).den = d.N := by
  constructor
  · simpa only [Parameters.shiftedTopB, zero_sub, neg_neg] using
      d.shiftedTopA_den_eq
  constructor
  · simpa only [sub_zero] using d.shiftedTopB_den_eq
  · simpa only [sub_zero] using d.shiftedTopA_den_eq

/-- Exact numerical least-common-multiple equality in GPRV's (Irr) criterion. -/
theorem Parameters.shiftedDifferences_lcm_eq (d : Parameters) :
    Nat.lcm ((0 : ℚ) - d.shiftedTopB).den
      (Nat.lcm (d.shiftedTopB - 0).den (d.shiftedTopA - 0).den) = d.N := by
  rcases d.shiftedDifferences_den_eq with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]
  simp

end PaperIIClean
