
import PaperIIClean.EulerQuotientGeometry
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
Paper II, authoritative LaTeX manuscript uploaded 2026-11-24.

Labels:
  eq:Dickson-def
  eq:Dickson-curve
  prop:Dickson-quotient
  prop:RM-algebraic
  eq:Dplus-factor
  eq:Dminus-factor

This module proves algebraic identities only, not geometric or
cohomological realization, separability, genus, Jacobian isogenies
or descent of endomorphisms.
-/

namespace PaperIIClean.Module6A

open Polynomial

/-- The consecutive pair (D_n,D_(n+1)) over the integers. -/
noncomputable def dicksonPair : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (C 2, X)
  | n + 1 =>
      let P := dicksonPair n
      (P.2, X * P.2 - P.1)

/-- The manuscript's Dickson polynomial D_n. -/
noncomputable def dickson (n : ℕ) : Polynomial ℤ :=
  (dicksonPair n).1

theorem dickson_zero :
    dickson 0 = C 2 := rfl

theorem dickson_one :
    dickson 1 = X := rfl

theorem dickson_recurrence (n : ℕ) :
    dickson (n+1+1) =
      X * dickson (n+1) - dickson n := rfl

theorem dickson_two :
    dickson 2 = X^2 - C 2 := by
  change dickson (0+1+1) = X^2 - C 2
  rw [dickson_recurrence,
    show (0+1 : ℕ) = 1 by rfl,
    dickson_one, dickson_zero]
  ring

theorem dickson_three :
    dickson 3 = X^3 - 3*X := by
  change dickson (1+1+1) = X^3 - 3*X
  rw [dickson_recurrence,
    show (1+1 : ℕ) = 2 by rfl,
    dickson_two, dickson_one]
  rw [show (C (2 : ℤ) : Polynomial ℤ) = 2 by norm_num]
  ring

section FieldIdentities

variable {K : Type*} [Field K]

/-- The elementary recurrence satisfied by u^n+(u^(-1))^n. -/
theorem power_sum_recurrence
    (u : K) (hu : u ≠ 0) (n : ℕ) :
    (u + u⁻¹) * (u^(n+1) + (u⁻¹)^(n+1)) -
      (u^n + (u⁻¹)^n) =
        u^(n+1+1) + (u⁻¹)^(n+1+1) := by
  simp only [pow_succ]
  have h : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  linear_combination (u^n + (u⁻¹)^n) * h

/-- Equation Dickson-def, proved by simultaneous induction
on consecutive terms. -/
theorem dickson_eval_power_sum
    (u : K) (hu : u ≠ 0) (n : ℕ) :
    (dickson n).eval₂ (Int.castRingHom K) (u + u⁻¹) =
      u^n + (u⁻¹)^n := by
  have hpair : ∀ j : ℕ,
      (dickson j).eval₂ (Int.castRingHom K) (u + u⁻¹) =
        u^j + (u⁻¹)^j ∧
      (dickson (j+1)).eval₂
        (Int.castRingHom K) (u + u⁻¹) =
          u^(j+1) + (u⁻¹)^(j+1) := by
    intro j
    induction j with
    | zero =>
      constructor
      · simp [dickson_zero, pow_zero, one_add_one_eq_two]
      · simp [dickson_one]
    | succ j ih =>
      constructor
      · exact ih.2
      · rw [dickson_recurrence,
          Polynomial.eval₂_sub,
          Polynomial.eval₂_mul,
          Polynomial.eval₂_X,
          ih.1, ih.2]
        exact power_sum_recurrence u hu j
  exact (hpair n).1

/-- Same formula with inverse of the power,
as used in Module 5. -/
theorem dickson_eval_power_inv
    (u : K) (hu : u ≠ 0) (n : ℕ) :
    (dickson n).eval₂ (Int.castRingHom K) (u + u⁻¹) =
      u^n + (u^n)⁻¹ := by
  simpa only [inv_pow] using
    dickson_eval_power_sum u hu n

/-- D_n(2)=2, as used in the quotient separability argument. -/
theorem dickson_eval_two (n : ℕ) :
    (dickson n).eval₂ (Int.castRingHom K) 2 = 2 := by
  have h := dickson_eval_power_sum (1 : K) one_ne_zero n
  simpa only [inv_one, one_pow, one_add_one_eq_two] using h

/-- Algebraic identity underlying the factorization at cusp 1. -/
theorem dickson_minus_two
    (u : K) (hu : u ≠ 0) (n : ℕ) :
    (dickson n).eval₂ (Int.castRingHom K) (u+u⁻¹) - 2 =
      (u^n-1)^2 / u^n := by
  rw [dickson_eval_power_inv u hu n]
  have hn : u^n ≠ 0 := pow_ne_zero n hu
  field_simp [hn]
  ring

/-- Algebraic identity underlying the factorization at cusp 0. -/
theorem dickson_plus_two
    (u : K) (hu : u ≠ 0) (n : ℕ) :
    (dickson n).eval₂ (Int.castRingHom K) (u+u⁻¹) + 2 =
      (u^n+1)^2 / u^n := by
  rw [dickson_eval_power_inv u hu n]
  have hn : u^n ≠ 0 := pow_ne_zero n hu
  field_simp [hn]
  ring

/-- The exact scalar equation of the manuscript's
hyperelliptic model.
The odd denominator is written N=2*k+1. -/
theorem quotient_dickson_equation
    (xi u v : K) (k : ℕ) (hu : u ≠ 0)
    (hv : v^2 =
      (u^(2*k+1))^2 + 2*(1-2*xi)*u^(2*k+1)+1) :
    (v*(u-1)/u^(k+1))^2 =
      (u+u⁻¹-2) *
        ((dickson (2*k+1)).eval₂
          (Int.castRingHom K) (u+u⁻¹)+2-4*xi) := by
  rw [dickson_eval_power_inv u hu (2*k+1)]
  exact PaperIIClean.Module5.quotient_w_square
    xi u v k hu hv

/-- The same equation directly from the Euler quadratic,
with V substituted. -/
theorem euler_to_dickson_equation
    (xi x u : K) (k : ℕ) (hu : u ≠ 0)
    (h : xi*x^2-(1+u^(2*k+1))*x+u^(2*k+1)=0) :
    ((2*xi*x-(1+u^(2*k+1)))*(u-1)/u^(k+1))^2 =
      (u+u⁻¹-2) *
        ((dickson (2*k+1)).eval₂
          (Int.castRingHom K) (u+u⁻¹)+2-4*xi) := by
  exact quotient_dickson_equation
    xi u (2*xi*x-(1+u^(2*k+1))) k hu
    (PaperIIClean.Module5.euler_v_square
      xi x (u^(2*k+1)) h)

/-- Deck transformation preserves the Euler quadratic
if zeta^N=1. -/
theorem deck_preserves_euler
    (xi x u zeta : K) (N : ℕ)
    (hz : zeta^N=1)
    (h : xi*x^2-(1+u^N)*x+u^N=0) :
    xi*x^2-(1+(zeta*u)^N)*x+(zeta*u)^N=0 := by
  simpa only [mul_pow, hz, one_mul] using h

/-- The deck transformation conjugated by inversion
acts by zeta inverse. -/
theorem inversion_deck_conjugation (u zeta : K) :
    (zeta*u⁻¹)⁻¹ = zeta⁻¹*u := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hz : zeta = 0
  · simp [hz]
  field_simp [hu, hz]

/-- The two coordinate identities giving the conjugation
on the Euler chart. -/
theorem inversion_deck_coordinates
    (xi x u zeta : K)
    (hxi : xi ≠ 0) (hx : x ≠ 0) :
    (1/(xi*(1/(xi*x))), (zeta*u⁻¹)⁻¹) =
      (x, zeta⁻¹*u) := by
  rw [PaperIIClean.Module5.inversion_x_twice xi x hxi hx,
    inversion_deck_conjugation]

end FieldIdentities

/-- Algebraic commutation behind T=sigma+sigma^{-1},
given both conjugation relations.

This is a ring identity, not a statement about a Jacobian. -/
theorem symmetric_operator_commutes
    {R : Type*} [Ring R]
    (i s sinv : R)
    (h1 : i*s=sinv*i)
    (h2 : i*sinv=s*i) :
    i*(s+sinv)=(s+sinv)*i := by
  rw [mul_add, add_mul, h1, h2, add_comm (sinv*i) (s*i)]

end PaperIIClean.Module6A

#print axioms PaperIIClean.Module6A.dickson_zero
#print axioms PaperIIClean.Module6A.dickson_one
#print axioms PaperIIClean.Module6A.dickson_recurrence
#print axioms PaperIIClean.Module6A.dickson_two
#print axioms PaperIIClean.Module6A.dickson_three
#print axioms PaperIIClean.Module6A.power_sum_recurrence
#print axioms PaperIIClean.Module6A.dickson_eval_power_sum
#print axioms PaperIIClean.Module6A.dickson_eval_power_inv
#print axioms PaperIIClean.Module6A.dickson_eval_two
#print axioms PaperIIClean.Module6A.dickson_minus_two
#print axioms PaperIIClean.Module6A.dickson_plus_two
#print axioms PaperIIClean.Module6A.quotient_dickson_equation
#print axioms PaperIIClean.Module6A.euler_to_dickson_equation
#print axioms PaperIIClean.Module6A.deck_preserves_euler
#print axioms PaperIIClean.Module6A.inversion_deck_conjugation
#print axioms PaperIIClean.Module6A.inversion_deck_coordinates
#print axioms PaperIIClean.Module6A.symmetric_operator_commutes
