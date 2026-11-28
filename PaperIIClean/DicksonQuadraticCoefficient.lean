import PaperIIClean.DicksonDeckAlgebra
import PaperIIClean.IndexedCyclotomicCentres
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! Paper II, lem:quadratic-coeff and lem:ternary-centers.
Formal derivatives of the actual integer Dickson polynomial after scalar
extension. The local valuation of the opposite centre offset and the
full cusp factorization are separate obligations. -/
namespace PaperIIClean.Module26
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

/-- Scalar extension of the Dickson polynomial of Module 6A. -/
def D (K : Type*) [Field K] (n : ℕ) : Polynomial K :=
  (Module6A.dickson n).map (Int.castRingHom K)

theorem D_zero : D K 0 = C 2 := by
  simp [D, Module6A.dickson_zero]
  exact (map_natCast (C : K →+* Polynomial K) 2).symm

theorem D_one : D K 1 = X := by
  simp [D, Module6A.dickson_one]

theorem D_recurrence (n : ℕ) : D K (n+1+1) = X*D K (n+1)-D K n := by
  simp [D, Module6A.dickson_recurrence n]

theorem D_eval (u : K) (hu : u ≠ 0) (n : ℕ) :
    (D K n).eval (u+u⁻¹) = u^n+(u⁻¹)^n := by
  unfold D
  rw [Polynomial.eval_map]
  exact Module6A.dickson_eval_power_sum u hu n

/-- Recurrence for first derivatives, at any field element. -/
theorem first_recurrence (x : K) (n : ℕ) :
    (derivative (D K (n+1+1))).eval x =
      (D K (n+1)).eval x + x*(derivative (D K (n+1))).eval x -
        (derivative (D K n)).eval x := by
  rw [D_recurrence]
  simp [derivative_sub, derivative_mul]

/-- Recurrence for second derivatives, at any field element. -/
theorem second_recurrence (x : K) (n : ℕ) :
    (derivative (derivative (D K (n+1+1)))).eval x =
      2*(derivative (D K (n+1))).eval x +
      x*(derivative (derivative (D K (n+1)))).eval x -
      (derivative (derivative (D K n))).eval x := by
  rw [D_recurrence]
  simp [derivative_sub, derivative_add, derivative_mul, two_mul]
  ring

/-- First derivative of D_n at u+u⁻¹, with the denominator cleared. -/
theorem first_identity (u : K) (hu : u ≠ 0) (n : ℕ) :
    (u-u⁻¹)*(derivative (D K n)).eval (u+u⁻¹) =
      (n : K)*(u^n-(u⁻¹)^n) := by
  have h : ∀ j : ℕ,
      (u-u⁻¹)*(derivative (D K j)).eval (u+u⁻¹) = (j : K)*(u^j-(u⁻¹)^j) ∧
      (u-u⁻¹)*(derivative (D K (j+1))).eval (u+u⁻¹) =
        ((j+1 : ℕ) : K)*(u^(j+1)-(u⁻¹)^(j+1)) := by
    intro j
    induction j with
    | zero =>
      constructor
      · simp [D_zero]
      · simp [D_one]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [first_recurrence, D_eval u hu (j+1)]
      have h₀ := ih.1
      have h₁ := ih.2
      have huv : u*u⁻¹ = 1 := mul_inv_cancel₀ hu
      simp only [Nat.cast_add, Nat.cast_one, pow_succ] at h₁ ⊢
      linear_combination (u+u⁻¹)*h₁ - h₀ + (j : K)*(u^j-(u⁻¹)^j)*huv
  exact (h n).1

/-- Second derivative identity, valid before specialization to a critical point. -/
theorem second_identity (u : K) (hu : u ≠ 0) (n : ℕ) :
    (u-u⁻¹)^2*(derivative (derivative (D K n))).eval (u+u⁻¹) +
      (u+u⁻¹)*(derivative (D K n)).eval (u+u⁻¹) =
      (n : K)^2*(u^n+(u⁻¹)^n) := by
  have h : ∀ j : ℕ,
      (u-u⁻¹)^2*(derivative (derivative (D K j))).eval (u+u⁻¹) +
        (u+u⁻¹)*(derivative (D K j)).eval (u+u⁻¹) =
          (j : K)^2*(u^j+(u⁻¹)^j) ∧
      (u-u⁻¹)^2*(derivative (derivative (D K (j+1)))).eval (u+u⁻¹) +
        (u+u⁻¹)*(derivative (D K (j+1))).eval (u+u⁻¹) =
          ((j+1 : ℕ) : K)^2*(u^(j+1)+(u⁻¹)^(j+1)) := by
    intro j
    induction j with
    | zero =>
      constructor
      · simp [D_zero]
      · simp [D_one]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [second_recurrence, first_recurrence, D_eval u hu (j+1)]
      have h₀ := ih.1
      have h₁ := ih.2
      have hf := first_identity u hu (j+1)
      have huv : u*u⁻¹ = 1 := mul_inv_cancel₀ hu
      simp only [Nat.cast_add, Nat.cast_one, pow_succ] at h₁ hf ⊢
      linear_combination (u+u⁻¹)*h₁ - h₀ + 2*(u-u⁻¹)*hf +
        (j : K)^2*(u^j+(u⁻¹)^j)*huv
  exact (h n).1

/-- The inverse power equals the power when the latter squares to one. -/
theorem inverse_power_eq (u : K) (n : ℕ) (h : (u^n)^2 = 1) :
    (u⁻¹)^n = u^n := by
  rw [inv_pow]
  have h0 : u^n ≠ 0 := by
    intro hz
    simp [hz] at h
  apply mul_right_cancel₀ h0
  rw [inv_mul_cancel₀ h0, ← pow_two, h]

/-- The half-range excludes the ramified parameters u = u⁻¹. -/
theorem difference_ne_zero (u : K) (hu : u ≠ 0) (h : u^2 ≠ 1) : u-u⁻¹ ≠ 0 := by
  intro hd
  have he : u = u⁻¹ := sub_eq_zero.mp hd
  apply h
  calc
    u^2 = u*u := pow_two u
    _ = u*u⁻¹ := congrArg (fun t : K => u*t) he
    _ = 1 := mul_inv_cancel₀ hu

/-- The first derivative vanishes at each nonexceptional signed centre. -/
theorem critical_first (u : K) (hu : u ≠ 0) (hneq : u^2 ≠ 1) (n : ℕ)
    (h : (u^n)^2 = 1) : (derivative (D K n)).eval (u+u⁻¹) = 0 := by
  have hf := first_identity u hu n
  rw [inverse_power_eq u n h, sub_self, mul_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_left (difference_ne_zero u hu hneq)

/-- The exact second derivative formula in the manuscript. -/
theorem critical_second (u : K) (hu : u ≠ 0) (hneq : u^2 ≠ 1) (n : ℕ)
    (h : (u^n)^2 = 1) :
    ((u+u⁻¹)^2-4)*(derivative (derivative (D K n))).eval (u+u⁻¹) =
      2*(n : K)^2*u^n := by
  have hs := second_identity u hu n
  rw [critical_first u hu hneq n h, mul_zero, add_zero, inverse_power_eq u n h] at hs
  rw [Module9.centre_square_factor u hu]
  linear_combination hs

/-- A root at which the formal derivative vanishes admits a quadratic factor. -/
theorem double_factor (P : Polynomial K) (c : K) (hroot : P.eval c = 0)
    (hder : (derivative P).eval c = 0) :
    ∃ H : Polynomial K, P = (X-C c)^2*H := by
  have hd : X-C c ∣ P := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨Q, hQ⟩ := hd
  have hQr : Q.eval c = 0 := by
    simpa [hQ, derivative_mul, derivative_X_sub_C] using hder
  obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.mpr (show Q.IsRoot c from hQr)
  refine ⟨H, ?_⟩
  rw [hQ, hH, pow_two, mul_assoc]

/-- The second derivative extracts twice the remaining factor at a double root. -/
theorem double_factor_second (P H : Polynomial K) (c : K)
    (h : P = (X-C c)^2*H) : (derivative (derivative P)).eval c = 2*H.eval c := by
  simp [h, pow_two, derivative_mul, two_mul]
  ring

/-- Construct the actual local quadratic factor of D_n(Z)-2u^n. -/
theorem critical_factor (u : K) (hu : u ≠ 0) (hneq : u^2 ≠ 1) (n : ℕ)
    (h : (u^n)^2 = 1) :
    ∃ H : Polynomial K, D K n-C (2*u^n) = (X-C (u+u⁻¹))^2*H := by
  apply double_factor
  · rw [eval_sub, D_eval u hu n, inverse_power_eq u n h, eval_C]
    ring
  · rw [derivative_sub, derivative_C, sub_zero]
    exact critical_first u hu hneq n h

/-- The exact product for the quadratic coefficient, with no assumed derivative identity. -/
theorem critical_coefficient [CharZero K] (u : K) (hu : u ≠ 0) (hneq : u^2 ≠ 1)
    (n : ℕ) (h : (u^n)^2 = 1) (H : Polynomial K)
    (hH : D K n-C (2*u^n) = (X-C (u+u⁻¹))^2*H) :
    H.eval (u+u⁻¹)*((u+u⁻¹)^2-4) = (n : K)^2*u^n := by
  have hd := double_factor_second _ H (u+u⁻¹) hH
  simp only [derivative_sub, derivative_C, sub_zero] at hd
  have hs := critical_second u hu hneq n h
  rw [hd] at hs
  linear_combination hs / 2

/-- The positive indexed centre satisfies the hypotheses of critical_coefficient. -/
theorem indexed_square_ne_one {z : K} {N j : ℕ} (hz : IsPrimitiveRoot z N)
    (hj : 0 < j) (hh : 2*j < N) : (z^j)^2 ≠ 1 := by
  rw [← pow_mul, Nat.mul_comm j 2]
  exact hz.pow_ne_one_of_pos_of_lt (by omega) hh

/-- Actual positive-centre factor and exact coefficient product. -/
theorem positive_centre_factor [CharZero K] {z : K} {N j : ℕ}
    (hz : IsPrimitiveRoot z N) (hj : 0 < j) (hh : 2*j < N) :
    ∃ H : Polynomial K, D K N-C 2 = (X-C (Module25.centrePlus z j))^2*H ∧
      H.eval (Module25.centrePlus z j)*((Module25.centrePlus z j)^2-4) = (N : K)^2 := by
  have hu := pow_ne_zero j (hz.ne_zero (show N ≠ 0 by omega))
  have hneq := indexed_square_ne_one hz hj hh
  have hpow := Module25.indexed_root_power hz j
  have hs : ((z^j)^N)^2 = 1 := by rw [hpow, one_pow]
  obtain ⟨H, hH⟩ := critical_factor (z^j) hu hneq N hs
  have hc := critical_coefficient (z^j) hu hneq N hs H hH
  rw [hpow, mul_one] at hH hc
  exact ⟨H, hH, hc⟩

/-- Actual negative-centre factor and exact coefficient product for odd N. -/
theorem negative_centre_factor [CharZero K] {z : K} {N j : ℕ}
    (hz : IsPrimitiveRoot z N) (hodd : Odd N) (hj : 0 < j) (hh : 2*j < N) :
    ∃ H : Polynomial K, D K N+C 2 = (X-C (Module25.centreMinus z j))^2*H ∧
      H.eval (Module25.centreMinus z j)*((Module25.centreMinus z j)^2-4) = -(N : K)^2 := by
  have hu : -(z^j) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero j (hz.ne_zero (show N ≠ 0 by omega)))
  have hneq : (-(z^j))^2 ≠ 1 := by
    simpa only [neg_sq] using indexed_square_ne_one hz hj hh
  have hpow : (-(z^j))^N = -1 := by
    rw [hodd.neg_pow, Module25.indexed_root_power hz j]
  have hs : ((-(z^j))^N)^2 = 1 := by rw [hpow]; norm_num
  obtain ⟨H, hH⟩ := critical_factor (-(z^j)) hu hneq N hs
  have hc := critical_coefficient (-(z^j)) hu hneq N hs H hH
  have hcentre : -(z^j)+(-(z^j))⁻¹ = Module25.centreMinus z j := by
    rw [inv_neg, Module25.centreMinus, Module25.centrePlus]
    ring
  rw [hcentre, hpow] at hH hc
  refine ⟨H, ?_, ?_⟩
  · simpa only [mul_neg, mul_one, map_neg, sub_neg_eq_add] using hH
  · simpa only [mul_neg, mul_one] using hc

end
end PaperIIClean.Module26

#print axioms PaperIIClean.Module26.D
#print axioms PaperIIClean.Module26.D_zero
#print axioms PaperIIClean.Module26.D_one
#print axioms PaperIIClean.Module26.D_recurrence
#print axioms PaperIIClean.Module26.D_eval
#print axioms PaperIIClean.Module26.first_recurrence
#print axioms PaperIIClean.Module26.second_recurrence
#print axioms PaperIIClean.Module26.first_identity
#print axioms PaperIIClean.Module26.second_identity
#print axioms PaperIIClean.Module26.inverse_power_eq
#print axioms PaperIIClean.Module26.difference_ne_zero
#print axioms PaperIIClean.Module26.critical_first
#print axioms PaperIIClean.Module26.critical_second
#print axioms PaperIIClean.Module26.double_factor
#print axioms PaperIIClean.Module26.double_factor_second
#print axioms PaperIIClean.Module26.critical_factor
#print axioms PaperIIClean.Module26.critical_coefficient
#print axioms PaperIIClean.Module26.indexed_square_ne_one
#print axioms PaperIIClean.Module26.positive_centre_factor
#print axioms PaperIIClean.Module26.negative_centre_factor
