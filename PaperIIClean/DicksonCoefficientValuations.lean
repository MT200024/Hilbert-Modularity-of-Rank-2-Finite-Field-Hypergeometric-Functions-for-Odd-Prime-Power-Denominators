import PaperIIClean.DicksonQuadraticCoefficient
import Mathlib.Tactic

/-! Paper II: lem:quadratic-coeff, lem:ternary-centers, and the
endpoint derivative used in prop:twin-splitting-zero. All valuations
are actual multiplicative valuations with discrete value group, normalized
at the rational prime. The normalized order is used only for nonzero
arguments in the coefficient identities. -/
namespace PaperIIClean.Module27
open Polynomial WithZero
noncomputable section

section Valuations
variable {K : Type*} [Field K]
variable (w : Valuation K ℤᵐ⁰) (p : ℕ)

/-- A natural multiple of an element cannot increase its multiplicative value. -/
theorem nat_multiple_value_le (x : K) (n : ℕ) : w ((n : K)*x) ≤ w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact w.map_add_le ih le_rfl

/-- Rational integers are integral for the valuation. -/
theorem nat_value_le_one (n : ℕ) : w (n : K) ≤ 1 := by
  simpa only [mul_one, map_one] using nat_multiple_value_le w (1 : K) n

/-- Nonzero log at the prime forces its value strictly below one. -/
theorem prime_value_lt_one (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (p : K) < 1 := by
  apply lt_of_le_of_ne (nat_value_le_one w p)
  intro h
  exact hpval (by rw [h, WithZero.log_one])

/-- Two is a unit when the normalizing rational prime is odd. -/
theorem two_value_one (hodd : Odd p) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (2 : K) = 1 := by
  have h2le : w (2 : K) ≤ 1 := by
    have h := nat_value_le_one w 2
    norm_num at h
    exact h
  by_contra h2
  have h2lt := lt_of_le_of_ne h2le h2
  obtain ⟨m, hm⟩ := hodd
  have hrel : (1 : K) = (p : K) - (m : K)*2 := by
    have hn : p = m*2+1 := by omega
    have hcast : (p : K) = (m : K)*2+1 := by
      have hc := congrArg (fun n : ℕ => (n : K)) hn
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hc
    rw [hcast]
    ring
  have hmle := nat_multiple_value_le w (2 : K) m
  have hneg : w (-((m : K)*2)) ≤ w (2 : K) := by rw [w.map_neg]; exact hmle
  have hle : w (1 : K) ≤ max (w (p : K)) (w (2 : K)) := by
    rw [hrel, sub_eq_add_neg]
    exact w.map_add_le (le_max_left _ _) (hneg.trans (le_max_right _ _))
  rw [map_one] at hle
  exact (not_lt_of_ge hle) (max_lt_iff.mpr ⟨prime_value_lt_one w p hpval, h2lt⟩)

/-- A nontrivial p-power root differs from one by a nonunit. -/
theorem root_difference_lt_one (a : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : u^(p^a) = 1) (hu1 : u ≠ 1) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (1-u) < 1 := by
  have hN : p^a ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  have hw := Module24.root_value_one w hN hu
  have hle : w (1-u) ≤ 1 := by
    rw [sub_eq_add_neg]
    apply w.map_add_le
    · rw [map_one]
    · rw [w.map_neg, hw]
  apply lt_of_le_of_ne hle
  intro he
  obtain ⟨s, hs⟩ := Module24.primitive_prime_power_of_pow p a hu hu1
  have hp := Module24.prime_value_as_root_power w p s hs
  rw [he, one_pow] at hp
  exact hpval (by rw [hp, WithZero.log_one])

/-- The opposite root offset is a unit. -/
theorem root_sum_value_one (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p) {u : K}
    (hu : u^(p^a) = 1) (hu1 : u ≠ 1) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (1+u) = 1 := by
  have hw := Module24.root_value_one w (pow_ne_zero a (Fact.out : Nat.Prime p).ne_zero) hu
  have hle : w (1+u) ≤ 1 := w.map_add_le (by rw [map_one]) hw.le
  by_contra he
  have hsum : w (2 : K) ≤ max (w (1+u)) (w (1-u)) := by
    rw [show (2 : K) = (1+u)+(1-u) by ring]
    exact w.map_add_le (le_max_left _ _) (le_max_right _ _)
  rw [two_value_one w p hodd hpval] at hsum
  exact (not_lt_of_ge hsum) (max_lt_iff.mpr ⟨lt_of_le_of_ne hle he,
    root_difference_lt_one w p a hu hu1 hpval⟩)

/-- The other offset at a positive centre has multiplicative value one. -/
theorem opposite_plus_value (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (Module25.centrePlus z j+2) = 1 := by
  have hz0 := hz.ne_zero (show p^a ≠ 0 by omega)
  have hu0 := pow_ne_zero j hz0
  have hw := Module24.root_value_one w (show p^a ≠ 0 by omega) (Module25.indexed_root_power hz j)
  have hs := root_sum_value_one w p a hodd (Module25.indexed_root_power hz j)
    (Module25.indexed_root_ne_one hz hj hh) hpval
  rw [show Module25.centrePlus z j+2 = (1+z^j)^2*(z^j)⁻¹ by
    unfold Module25.centrePlus
    have h := mul_inv_cancel₀ hu0
    linear_combination -(2+z^j)*h]
  rw [map_mul, map_pow, hs, one_pow, one_mul, Module24.inverse_unit_value w hu0 hw]

/-- The corresponding other offset at a negative centre is also a unit. -/
theorem opposite_minus_value (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (Module25.centreMinus z j-2) = 1 := by
  rw [show Module25.centreMinus z j-2 = -(Module25.centrePlus z j+2) by
    unfold Module25.centreMinus; ring, w.map_neg]
  exact opposite_plus_value w p a hodd hz hj hh hpval

/-- The square minus four has exactly the close-offset order. -/
theorem centre_square_order (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    Module25.vnorm w p ((Module25.centrePlus z j)^2-4) =
      2*Module25.vnorm w p (1-z^j) := by
  have ho := opposite_plus_value w p a hodd hz hj hh hpval
  have he := Module25.indexed_offsets_exact w p hz hj hh
  have hu0 := pow_ne_zero j (hz.ne_zero (show p^a ≠ 0 by omega))
  have hdiff := Module26.difference_ne_zero (z^j) hu0 (Module26.indexed_square_ne_one hz hj hh)
  have hsq : (Module25.centrePlus z j)^2-4 ≠ 0 := by
    unfold Module25.centrePlus
    rw [Module9.centre_square_factor (z^j) hu0]
    exact pow_ne_zero _ hdiff
  have hp : Module25.centrePlus z j-2 ≠ 0 := by
    intro h
    apply hsq
    rw [show (Module25.centrePlus z j)^2-4 =
      (Module25.centrePlus z j-2)*(Module25.centrePlus z j+2) by ring, h, zero_mul]
  have hm : Module25.centrePlus z j+2 ≠ 0 := by
    intro h
    rw [h, map_zero] at ho
    exact zero_ne_one ho
  rw [show (Module25.centrePlus z j)^2-4 =
    (Module25.centrePlus z j-2)*(Module25.centrePlus z j+2) by ring]
  unfold Module25.vnorm
  rw [Module24.normalized_mul w p _ _ hp hm]
  rw [Module24.normalized_unit w p ho, add_zero]
  exact he.2

/-- The square of the negative centre is the same square. -/
theorem negative_centre_square_order (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    Module25.vnorm w p ((Module25.centreMinus z j)^2-4) =
      2*Module25.vnorm w p (1-z^j) := by
  rw [Module25.centreMinus, neg_sq]
  exact centre_square_order w p a hodd hz hj hh hpval

/-- The normalized order of a power of the prime. -/
theorem prime_power_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (hpval : WithZero.log (w (p : K)) ≠ 0) :
    Module25.vnorm w p ((p : K)^a) = (a : ℚ) := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hprime : Module25.vnorm w p (p : K) = 1 := by
    unfold Module25.vnorm Module23.normalizedOrder
    exact div_self (by exact_mod_cast hpval)
  induction a with
  | zero => simp [Module25.vnorm, Module23.normalizedOrder]
  | succ a ih =>
    rw [pow_succ]
    have hm : Module25.vnorm w p ((p : K)^a*(p : K)) =
      Module25.vnorm w p ((p : K)^a)+Module25.vnorm w p (p : K) :=
      Module24.normalized_mul w p _ _ (pow_ne_zero a hp0) hp0
    rw [hm, ih, hprime, Nat.cast_succ]

/-- Apply valuations to either signed quadratic coefficient product. -/
theorem coefficient_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (c h : K)
    (hpval : WithZero.log (w (p : K)) ≠ 0)
    (hprod : h*(c^2-4) = ((p : K)^a)^2 ∨ h*(c^2-4) = -((p : K)^a)^2) :
    Module25.vnorm w p h = 2*(a : ℚ)-Module25.vnorm w p (c^2-4) := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hpow0 : ((p : K)^a)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp0)
  have hnonzero : h*(c^2-4) ≠ 0 := by
    rcases hprod with he | he
    · rw [he]; exact hpow0
    · rw [he]; exact neg_ne_zero.mpr hpow0
  have hmul : Module25.vnorm w p (h*(c^2-4)) =
    Module25.vnorm w p h+Module25.vnorm w p (c^2-4) :=
    Module24.normalized_mul w p h (c^2-4)
      (fun he => hnonzero (by rw [he, zero_mul])) (fun he => hnonzero (by rw [he, mul_zero]))
  have hsq : Module25.vnorm w p (((p : K)^a)^2) = 2*(a : ℚ) := by
    rw [← pow_mul, prime_power_order w p (a*2) hpval]
    push_cast
    ring
  have hvalue : Module25.vnorm w p (h*(c^2-4)) = 2*(a : ℚ) := by
    rcases hprod with he | he
    · rw [he, hsq]
    · rw [he]
      exact (Module24.normalized_neg w p _).trans hsq
  linarith

/-- The actual positive quadratic factor has the manuscript's exact order. -/
theorem positive_quadratic_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    ∃ H : Polynomial K, Module26.D K (p^a)-C 2 = (X-C (Module25.centrePlus z j))^2*H ∧
      Module25.vnorm w p (H.eval (Module25.centrePlus z j)) =
        2*(a : ℚ)-2*Module25.vnorm w p (1-z^j) := by
  obtain ⟨H, hH, hc⟩ := Module26.positive_centre_factor hz hj hh
  refine ⟨H, hH, ?_⟩
  rw [Nat.cast_pow] at hc
  rw [coefficient_order w p a _ _ hpval (Or.inl hc), centre_square_order w p a hodd hz hj hh hpval]

/-- The actual negative quadratic factor has the manuscript's exact order. -/
theorem negative_quadratic_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    ∃ H : Polynomial K, Module26.D K (p^a)+C 2 = (X-C (Module25.centreMinus z j))^2*H ∧
      Module25.vnorm w p (H.eval (Module25.centreMinus z j)) =
        2*(a : ℚ)-2*Module25.vnorm w p (1-z^j) := by
  obtain ⟨H, hH, hc⟩ := Module26.negative_centre_factor hz (hodd.pow : Odd (p^a)) hj hh
  refine ⟨H, hH, ?_⟩
  rw [Nat.cast_pow] at hc
  rw [coefficient_order w p a _ _ hpval (Or.inr hc), negative_centre_square_order w p a hodd hz hj hh hpval]


/-- Any two quadratic factorizations have the same evaluated coefficient. -/
theorem factor_value_unique [CharZero K] (P H J : Polynomial K) (c : K)
    (hH : P = (X-C c)^2*H) (hJ : P = (X-C c)^2*J) : H.eval c = J.eval c := by
  have h₁ := Module26.double_factor_second P H c hH
  have h₂ := Module26.double_factor_second P J c hJ
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  exact h₁.symm.trans h₂

/-- Equation eq:H-valuation for any positive-centre quadratic factor. -/
theorem positive_factor_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0)
    (H : Polynomial K) (hH : Module26.D K (p^a)-C 2 = (X-C (Module25.centrePlus z j))^2*H) :
    Module25.vnorm w p (H.eval (Module25.centrePlus z j)) =
      2*(a : ℚ)-2*Module25.vnorm w p (1-z^j) := by
  obtain ⟨J, hJ, hv⟩ := positive_quadratic_order w p a hodd hz hj hh hpval
  rw [factor_value_unique _ H J _ hH hJ]
  exact hv

/-- Equation eq:H-valuation for any negative-centre quadratic factor. -/
theorem negative_factor_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0)
    (H : Polynomial K) (hH : Module26.D K (p^a)+C 2 = (X-C (Module25.centreMinus z j))^2*H) :
    Module25.vnorm w p (H.eval (Module25.centreMinus z j)) =
      2*(a : ℚ)-2*Module25.vnorm w p (1-z^j) := by
  obtain ⟨J, hJ, hv⟩ := negative_quadratic_order w p a hodd hz hj hh hpval
  rw [factor_value_unique _ H J _ hH hJ]
  exact hv

end Valuations

section Endpoints
variable {K : Type*} [Field K]

/-- Endpoint values of the actual Dickson polynomials. -/
theorem endpoint_plus_value (n : ℕ) : (Module26.D K n).eval 2 = 2 := by
  have h := Module26.D_eval (1 : K) one_ne_zero n
  simpa only [inv_one, one_pow, one_add_one_eq_two] using h

/-- The simple-root derivative at the positive endpoint, by recurrence. -/
theorem endpoint_plus_derivative (n : ℕ) :
    (derivative (Module26.D K n)).eval 2 = (n : K)^2 := by
  have h : ∀ j : ℕ,
      (derivative (Module26.D K j)).eval 2 = (j : K)^2 ∧
      (derivative (Module26.D K (j+1))).eval 2 = ((j+1 : ℕ) : K)^2 := by
    intro j
    induction j with
    | zero => simp [Module26.D_zero, Module26.D_one]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [Module26.first_recurrence, endpoint_plus_value, ih.1, ih.2]
      push_cast
      ring
  exact (h n).1

/-- Endpoint values at minus two, with their parity sign. -/
theorem endpoint_minus_value (n : ℕ) :
    (Module26.D K n).eval (-2) = 2*(-1 : K)^n := by
  have h := Module26.D_eval (-1 : K) (neg_ne_zero.mpr one_ne_zero) n
  have hx : (-1 : K)+(-1 : K)⁻¹ = -2 := by norm_num
  rw [hx, inv_neg, inv_one] at h
  rw [two_mul]
  exact h

/-- The derivative at minus two, including the parity sign. -/
theorem endpoint_minus_derivative (n : ℕ) :
    (derivative (Module26.D K n)).eval (-2) = -((-1 : K)^n)*(n : K)^2 := by
  have h : ∀ j : ℕ,
      (derivative (Module26.D K j)).eval (-2) = -((-1 : K)^j)*(j : K)^2 ∧
      (derivative (Module26.D K (j+1))).eval (-2) = -((-1 : K)^(j+1))*((j+1 : ℕ) : K)^2 := by
    intro j
    induction j with
    | zero => simp [Module26.D_zero, Module26.D_one]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [Module26.first_recurrence, endpoint_minus_value, ih.1, ih.2]
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  exact (h n).1

/-- At the negative simple centre the derivative is N squared for odd N. -/
theorem odd_endpoint_derivative (n : ℕ) (hn : Odd n) :
    (derivative (Module26.D K n)).eval (-2) = (n : K)^2 := by
  rw [endpoint_minus_derivative, hn.neg_pow, one_pow, neg_neg, one_mul]

end Endpoints
end
end PaperIIClean.Module27

#print axioms PaperIIClean.Module27.nat_multiple_value_le
#print axioms PaperIIClean.Module27.nat_value_le_one
#print axioms PaperIIClean.Module27.prime_value_lt_one
#print axioms PaperIIClean.Module27.two_value_one
#print axioms PaperIIClean.Module27.root_difference_lt_one
#print axioms PaperIIClean.Module27.root_sum_value_one
#print axioms PaperIIClean.Module27.opposite_plus_value
#print axioms PaperIIClean.Module27.opposite_minus_value
#print axioms PaperIIClean.Module27.centre_square_order
#print axioms PaperIIClean.Module27.negative_centre_square_order
#print axioms PaperIIClean.Module27.prime_power_order
#print axioms PaperIIClean.Module27.coefficient_order
#print axioms PaperIIClean.Module27.positive_quadratic_order
#print axioms PaperIIClean.Module27.negative_quadratic_order
#print axioms PaperIIClean.Module27.factor_value_unique
#print axioms PaperIIClean.Module27.positive_factor_order
#print axioms PaperIIClean.Module27.negative_factor_order
#print axioms PaperIIClean.Module27.endpoint_plus_value
#print axioms PaperIIClean.Module27.endpoint_plus_derivative
#print axioms PaperIIClean.Module27.endpoint_minus_value
#print axioms PaperIIClean.Module27.endpoint_minus_derivative
#print axioms PaperIIClean.Module27.odd_endpoint_derivative

/-! Statement-level forms of lem:center-bounds, lem:quadratic-coeff,
and lem:ternary-centers. Index j satisfies 0 < j and 2*j < N,
equivalent to the manuscript half-range for odd N. Both signs and
arbitrary choices of the complementary polynomial are included.
The discrete valuation is normalized at p; transport to the prescribed
algebraic-closure valuation remains a separate fidelity check. -/
namespace PaperIIClean.Manuscript.CyclotomicCentres
open Polynomial WithZero
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable (w : Valuation K ℤᵐ⁰)

theorem center_bounds (p a : ℕ) [Fact (Nat.Prime p)]
    {z : K} (hz : IsPrimitiveRoot z (p^a))
    (hpv : WithZero.log (w (p : K)) ≠ 0) :
    (∀ j : ℕ, 0 < j → 2*j < p^a →
      Module25.vnorm w p (Module25.centreMinus z j+2) =
        2*Module25.vnorm w p (1-z^j) ∧
      Module25.vnorm w p (Module25.centrePlus z j-2) =
        2*Module25.vnorm w p (1-z^j) ∧
      0 < 2*Module25.vnorm w p (1-z^j) ∧
      2*Module25.vnorm w p (1-z^j) ≤ 2/((p : ℚ)-1)) ∧
    (∀ j k : ℕ, 0 < j → j < k → 2*k < p^a →
      Module25.vnorm w p (Module25.centrePlus z k-Module25.centrePlus z j) =
        Module25.vnorm w p (1-z^(k-j)) + Module25.vnorm w p (1-z^(j+k)) ∧
      Module25.vnorm w p (Module25.centreMinus z k-Module25.centreMinus z j) =
        Module25.vnorm w p (Module25.centrePlus z k-Module25.centrePlus z j) ∧
      Module25.vnorm w p (Module25.centrePlus z k-Module25.centrePlus z j) ≤
        2/((p : ℚ)-1)) := by
  constructor
  · intro j hj hh
    obtain ⟨hm,hp⟩ := Module25.indexed_offsets_exact w p hz hj hh
    obtain ⟨hpos,hle⟩ := Module25.indexed_offset_bound w p a hz hj hh hpv
    rw [hm] at hpos hle
    exact ⟨hm,hp,hpos,hle⟩
  · intro j k hj hjk hk
    exact ⟨Module25.indexed_distance_exact w p hz hj hjk hk,
      Module25.signed_distance_eq w p z j k,
      Module25.indexed_distance_bound w p a hz hj hjk hk hpv⟩

theorem quadratic_coeff (p a : ℕ) [Fact (Nat.Prime p)] (ho : Odd p)
    {z : K} (hz : IsPrimitiveRoot z (p^a))
    (hpv : WithZero.log (w (p : K)) ≠ 0)
    (j : ℕ) (hj : 0 < j) (hh : 2*j < p^a) :
    (∀ H : Polynomial K,
      Module26.D K (p^a)+C 2 = (X-C (Module25.centreMinus z j))^2*H →
      Module25.vnorm w p (H.eval (Module25.centreMinus z j)) =
        2*(a : ℚ)-2*Module25.vnorm w p (1-z^j)) ∧
    (∀ H : Polynomial K,
      Module26.D K (p^a)-C 2 = (X-C (Module25.centrePlus z j))^2*H →
      Module25.vnorm w p (H.eval (Module25.centrePlus z j)) =
        2*(a : ℚ)-2*Module25.vnorm w p (1-z^j)) := by
  exact ⟨fun H hH => Module27.negative_factor_order w p a ho hz hj hh hpv H hH,
    fun H hH => Module27.positive_factor_order w p a ho hz hj hh hpv H hH⟩

theorem ternary_centers (b : ℕ) {z : K} (hz : IsPrimitiveRoot z (3^(b+1)))
    (hpv : WithZero.log (w (3 : K)) ≠ 0) :
    (∀ j : ℕ, 0 < j → 2*j < 3^(b+1) →
      0 < Module25.vnorm w 3 (Module25.centreMinus z j+2) ∧
      Module25.vnorm w 3 (Module25.centreMinus z j+2) ≤ 1 ∧
      (Module25.vnorm w 3 (Module25.centreMinus z j+2) = 1 ↔ j = 3^b)) ∧
    (∀ j k : ℕ, 0 < j → j < k → 2*k < 3^(b+1) →
      Module25.vnorm w 3 (Module25.centrePlus z k-Module25.centrePlus z j) ≤ 2/3 ∧
      Module25.vnorm w 3 (Module25.centreMinus z k-Module25.centreMinus z j) ≤ 2/3) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · intro j hj hh
    obtain ⟨hpos,hle⟩ := Module25.indexed_offset_bound w 3 (b+1) hz hj hh hpv
    refine ⟨hpos,?_,Module25.ternary_offset_eq_one w b hz hj hh hpv⟩
    norm_num at hle
    exact hle
  · intro j k hj hjk hk
    have h := Module25.ternary_indexed_distance_bound w b hz hj hjk hk hpv
    exact ⟨h,(Module25.signed_distance_eq w 3 z j k).trans_le h⟩


/-- The complete conjunction of the ternary-centres lemma, in the
normalized discrete-valued setting. The ordered pair of indices suffices
since interchanging them negates the differences without changing their
valuation. Transport to the prescribed algebraic-closure valuation is
tracked separately. -/
theorem ternary_centers_assembled (b : ℕ) {z : K}
    (hz : IsPrimitiveRoot z (3^(b+1)))
    (hpv : WithZero.log (w (3 : K)) ≠ 0) :
    (∀ j : ℕ, 0 < j → 2*j < 3^(b+1) →
      Module25.vnorm w 3 (Module25.centreMinus z j+2) =
        2*Module25.vnorm w 3 (1-z^j) ∧
      Module25.vnorm w 3 (Module25.centrePlus z j-2) =
        2*Module25.vnorm w 3 (1-z^j) ∧
      0 < 2*Module25.vnorm w 3 (1-z^j) ∧
      2*Module25.vnorm w 3 (1-z^j) ≤ 1 ∧
      (2*Module25.vnorm w 3 (1-z^j) = 1 ↔ j = 3^b)) ∧
    (∀ j k : ℕ, 0 < j → j < k → 2*k < 3^(b+1) →
      Module25.vnorm w 3 (Module25.centrePlus z k-Module25.centrePlus z j) =
        Module25.vnorm w 3 (1-z^(k-j)) + Module25.vnorm w 3 (1-z^(j+k)) ∧
      Module25.vnorm w 3 (Module25.centreMinus z k-Module25.centreMinus z j) =
        Module25.vnorm w 3 (Module25.centrePlus z k-Module25.centrePlus z j) ∧
      Module25.vnorm w 3 (Module25.centrePlus z k-Module25.centrePlus z j) ≤ 2/3 ∧
      Module25.vnorm w 3 (Module25.centreMinus z k-Module25.centreMinus z j) ≤ 2/3) ∧
    (∀ j : ℕ, 0 < j → 2*j < 3^(b+1) →
      (∀ H : Polynomial K,
        Module26.D K (3^(b+1))+C 2 = (X-C (Module25.centreMinus z j))^2*H →
        Module25.vnorm w 3 (H.eval (Module25.centreMinus z j)) =
          2*((b+1 : ℕ) : ℚ)-2*Module25.vnorm w 3 (1-z^j)) ∧
      (∀ H : Polynomial K,
        Module26.D K (3^(b+1))-C 2 = (X-C (Module25.centrePlus z j))^2*H →
        Module25.vnorm w 3 (H.eval (Module25.centrePlus z j)) =
          2*((b+1 : ℕ) : ℚ)-2*Module25.vnorm w 3 (1-z^j))) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc := center_bounds w 3 (b+1) hz hpv
  have ht := ternary_centers w b hz hpv
  refine ⟨?_, ?_, ?_⟩
  · intro j hj hh
    obtain ⟨hm,hp,_,_⟩ := hc.1 j hj hh
    obtain ⟨hpos,hle,heq⟩ := ht.1 j hj hh
    rw [hm] at hpos hle heq
    exact ⟨hm,hp,hpos,hle,heq⟩
  · intro j k hj hjk hk
    obtain ⟨he,hs,_⟩ := hc.2 j k hj hjk hk
    obtain ⟨hp,hm⟩ := ht.2 j k hj hjk hk
    exact ⟨he,hs,hp,hm⟩
  · intro j hj hh
    exact quadratic_coeff w 3 (b+1) (by decide) hz hpv j hj hh

end
end PaperIIClean.Manuscript.CyclotomicCentres
#print axioms PaperIIClean.Manuscript.CyclotomicCentres.center_bounds
#print axioms PaperIIClean.Manuscript.CyclotomicCentres.quadratic_coeff
#print axioms PaperIIClean.Manuscript.CyclotomicCentres.ternary_centers

#print axioms PaperIIClean.Manuscript.CyclotomicCentres.ternary_centers_assembled


/-! Manuscript centre lemmas over the rational value group of an algebraic
closure. These proofs use actual valuations, not a discrete restriction.
The existing polynomial and index definitions are unchanged. -/
namespace PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation
open Polynomial WithZero
noncomputable section

def normalizedOrder (pval xval : ℚᵐ⁰) : ℚ :=
  WithZero.log xval / WithZero.log pval

section RootValues
variable {K : Type*} [Field K]
variable (w : Valuation K ℚᵐ⁰)

theorem normalized_root_any_field (p s : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : IsPrimitiveRoot u (p^(s+1))) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    normalizedOrder (w (p : K)) (w (1-u)) =
      1 / ((p^s*(p-1) : ℕ) : ℚ) := by
  have hlog := congrArg (WithZero.log : ℚᵐ⁰ → ℚ)
    (PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation.prime_value_as_root_power w p s hu)
  rw [WithZero.log_pow, nsmul_eq_mul] at hlog
  have hd : (p^s*(p-1) : ℕ) ≠ 0 := by
    have hp := (Fact.out : Nat.Prime p).two_le
    exact mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
  have hdq : ((p^s*(p-1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hd
  unfold normalizedOrder
  apply (div_eq_div_iff hpval hdq).2
  rw [one_mul]
  exact (mul_comm _ _).trans hlog.symm

theorem normalized_root_bounds (p s : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : IsPrimitiveRoot u (p^(s+1))) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    0 < normalizedOrder (w (p : K)) (w (1-u)) ∧
    normalizedOrder (w (p : K)) (w (1-u)) ≤ 1 / ((p : ℚ)-1) := by
  rw [normalized_root_any_field w p s hu hpval]
  have hp := (Fact.out : Nat.Prime p).two_le
  have hpq : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (show 1 < p by omega)
  have hcast : ((p^s*(p-1) : ℕ) : ℚ) = (p : ℚ)^s*((p : ℚ)-1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
  rw [hcast]
  exact Module9.root_unity_value_bound (p : ℚ) hpq s

/-- A nontrivial root whose order divides p^a satisfies the uniform bound. -/
theorem power_root_bounds (p a : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : u^(p^a) = 1) (hu1 : u ≠ 1) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    0 < normalizedOrder (w (p : K)) (w (1-u)) ∧
    normalizedOrder (w (p : K)) (w (1-u)) ≤ 1 / ((p : ℚ)-1) := by
  obtain ⟨s, hs⟩ := Module24.primitive_prime_power_of_pow p a hu hu1
  exact normalized_root_bounds w p s hs hpval

end RootValues

section NormalizedCentre
variable {K : Type*} [Field K]
variable (w : Valuation K ℚᵐ⁰) (p : ℕ)

/-- The rational normalization is additive on products of nonzero elements. -/
theorem normalized_mul (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedOrder (w (p : K)) (w (x*y)) =
      normalizedOrder (w (p : K)) (w x) +
      normalizedOrder (w (p : K)) (w y) := by
  unfold normalizedOrder
  rw [map_mul, WithZero.log_mul (w.ne_zero_iff.mpr hx) (w.ne_zero_iff.mpr hy), add_div]

/-- Changing the sign of a field element preserves the normalized order. -/
theorem normalized_neg (x : K) :
    normalizedOrder (w (p : K)) (w (-x)) =
      normalizedOrder (w (p : K)) (w x) := by rw [w.map_neg]

/-- A unit with multiplicative valuation one has normalized order zero. -/
theorem normalized_unit {x : K} (hx : w x = 1) :
    normalizedOrder (w (p : K)) (w x) = 0 := by
  simp [normalizedOrder, hx]

/-- The inverse of a root of unity also has multiplicative value one. -/
theorem inverse_unit_value {x : K} (hx : x ≠ 0) (hw : w x = 1) : w x⁻¹ = 1 := by
  have h := congrArg (fun y : K => w y) (mul_inv_cancel₀ hx)
  rw [map_mul, hw, one_mul, map_one] at h
  exact h

/-- Actual valuation identity for a symmetric centre, with the root order as input. -/
theorem centre_offset_exact {u : K} {n : ℕ} (hn : n ≠ 0)
    (hu : u^n = 1) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    normalizedOrder (w (p : K)) (w (2-u-u⁻¹)) =
      2*normalizedOrder (w (p : K)) (w (1-u)) := by
  apply Module9.centre_offset_value (fun x => normalizedOrder (w (p : K)) (w x))
    (normalized_mul w p) u hu0 hu1
  apply normalized_unit w p
  rw [w.map_neg, inverse_unit_value w hu0 (PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation.root_value_one w hn hu)]

/-- The bound for either sign of a centre, for a nontrivial p-power root. -/
theorem centre_offset_bound (a : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : u^(p^a) = 1) (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (hpval : WithZero.log (w (p : K)) ≠ 0) :
    0 < normalizedOrder (w (p : K)) (w (2-u-u⁻¹)) ∧
    normalizedOrder (w (p : K)) (w (2-u-u⁻¹)) ≤ 2 / ((p : ℚ)-1) := by
  have hp := (Fact.out : Nat.Prime p).ne_zero
  rw [centre_offset_exact w p (pow_ne_zero a hp) hu hu0 hu1]
  obtain ⟨hpos, hle⟩ := power_root_bounds w p a hu hu1 hpval
  exact Module9.centre_offset_bound (p : ℚ) _ hpos hle

/-- The actual valuation of the difference of two distinct symmetric centres. -/
theorem centre_distance_exact {u v : K} {n : ℕ} (hn : n ≠ 0)
    (hv : v^n = 1) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hr : u/v ≠ 1) (hs : u⁻¹*v⁻¹ ≠ 1) :
    normalizedOrder (w (p : K)) (w ((u+u⁻¹)-(v+v⁻¹))) =
      normalizedOrder (w (p : K)) (w (1-u/v)) +
      normalizedOrder (w (p : K)) (w (1-u⁻¹*v⁻¹)) := by
  have hrel : u = v*(u/v) := by
    rw [mul_comm v (u/v)]
    exact (div_mul_cancel₀ u hv0).symm
  apply Module9.centre_distance_value (fun x => normalizedOrder (w (p : K)) (w x))
    (normalized_mul w p) u v (u/v) (u⁻¹*v⁻¹) hu0 hv0 hr hs hrel rfl
  apply normalized_unit w p
  rw [w.map_neg, PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation.root_value_one w hn hv]

/-- Distinct roots, not inverses of one another, give the uniform centre separation bound. -/
theorem centre_distance_bound (a : ℕ) [Fact (Nat.Prime p)] {u v : K}
    (hu : u^(p^a) = 1) (hv : v^(p^a) = 1)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (huv' : u*v ≠ 1)
    (hpval : WithZero.log (w (p : K)) ≠ 0) :
    normalizedOrder (w (p : K)) (w ((u+u⁻¹)-(v+v⁻¹))) ≤ 2/((p : ℚ)-1) := by
  have hp := (Fact.out : Nat.Prime p).ne_zero
  have hr : u/v ≠ 1 := by
    intro h
    apply huv
    have hh := (div_eq_iff hv0).mp h
    simpa only [one_mul] using hh
  have hs : u⁻¹*v⁻¹ ≠ 1 := by
    intro h
    apply huv'
    have hh : (u*v)*(u⁻¹*v⁻¹) = 1 := by
      calc
        _ = (u*u⁻¹)*(v*v⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hu0, mul_inv_cancel₀ hv0, one_mul]
    simpa only [h, mul_one] using hh
  have hrpow : (u/v)^(p^a) = 1 := by rw [div_pow, hu, hv, div_one]
  have hspow : (u⁻¹*v⁻¹)^(p^a) = 1 := by rw [mul_pow, inv_pow, inv_pow, hu, hv, inv_one, one_mul]
  rw [centre_distance_exact w p (pow_ne_zero a hp) hv hu0 hv0 hr hs]
  exact Module9.centre_distance_bound (p : ℚ) _ _
    (power_root_bounds w p a hrpow hr hpval).2
    (power_root_bounds w p a hspow hs hpval).2

end NormalizedCentre

/-- The rational normalization of an actual multiplicative valuation. -/
def vnorm {K : Type*} [Field K] (w : Valuation K ℚᵐ⁰) (p : ℕ) (x : K) : ℚ :=
  normalizedOrder (w (p : K)) (w x)

section Values
variable {K : Type*} [Field K]
variable (w : Valuation K ℚᵐ⁰) (p : ℕ)

/-- Inversion preserves the difference valuation for a nontrivial root. -/
theorem indexed_inverse_difference {u : K} {n : ℕ} (hn : n ≠ 0)
    (hu : u^n = 1) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    vnorm w p (1-u⁻¹) = vnorm w p (1-u) := by
  apply Module9.inverse_difference_value (vnorm w p) (normalized_mul w p) u hu0 hu1
  apply normalized_unit w p
  rw [w.map_neg, inverse_unit_value w hu0 (PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation.root_value_one w hn hu)]

/-- Exact offsets for both signs of an indexed centre. -/
theorem indexed_offsets_exact {z : K} {N j : ℕ} (hz : IsPrimitiveRoot z N)
    (hj : 0 < j) (hj' : 2*j < N) :
    vnorm w p (Module25.centreMinus z j+2) = 2*vnorm w p (1-z^j) ∧
    vnorm w p (Module25.centrePlus z j-2) = 2*vnorm w p (1-z^j) := by
  have hN : N ≠ 0 := by omega
  have h := centre_offset_exact w p hN (Module25.indexed_root_power hz j)
    (pow_ne_zero j (hz.ne_zero hN)) (Module25.indexed_root_ne_one hz hj hj')
  constructor
  · rw [show Module25.centreMinus z j+2 = 2-z^j-(z^j)⁻¹ by unfold Module25.centreMinus Module25.centrePlus; ring]
    exact h
  · rw [show Module25.centrePlus z j-2 = -(2-z^j-(z^j)⁻¹) by unfold Module25.centrePlus; ring]
    rw [show vnorm w p (-(2-z^j-(z^j)⁻¹)) = vnorm w p (2-z^j-(z^j)⁻¹) from
      normalized_neg w p _]
    exact h

/-- Exact distance formula for increasing indices, using positive exponents. -/
theorem indexed_distance_exact {z : K} {N j k : ℕ} (hz : IsPrimitiveRoot z N)
    (hj : 0 < j) (hjk : j < k) (hk : 2*k < N) :
    vnorm w p (Module25.centrePlus z k-Module25.centrePlus z j) =
      vnorm w p (1-z^(k-j)) + vnorm w p (1-z^(j+k)) := by
  have hN : N ≠ 0 := by omega
  have hz0 := hz.ne_zero hN
  have hj0 := pow_ne_zero j hz0
  have hk0 := pow_ne_zero k hz0
  have hratio : z^k/z^j = z^(k-j) := by
    apply (div_eq_iff hj0).2
    rw [← pow_add, show k-j+j = k by omega]
  have hinv : (z^k)⁻¹*(z^j)⁻¹ = (z^(j+k))⁻¹ := by
    rw [pow_add]
    field_simp [hz0]
  have hr : z^k/z^j ≠ 1 := by
    rw [hratio]
    exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hs : (z^k)⁻¹*(z^j)⁻¹ ≠ 1 := by
    rw [hinv]
    intro h
    have hmul := mul_inv_cancel₀ (pow_ne_zero (j+k) hz0)
    rw [h, mul_one] at hmul
    exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega) hmul
  change vnorm w p ((z^k+(z^k)⁻¹)-(z^j+(z^j)⁻¹)) = _
  have he := centre_distance_exact w p hN (Module25.indexed_root_power hz j) hk0 hj0 hr hs
  change vnorm w p ((z^k+(z^k)⁻¹)-(z^j+(z^j)⁻¹)) =
    vnorm w p (1-z^k/z^j)+vnorm w p (1-(z^k)⁻¹*(z^j)⁻¹) at he
  rw [he, hratio, hinv, indexed_inverse_difference w p hN (Module25.indexed_root_power hz (j+k))
    (pow_ne_zero _ hz0) (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega))]

/-- The two signed centre distances agree. -/
theorem signed_distance_eq (z : K) (j k : ℕ) :
    vnorm w p (Module25.centreMinus z k-Module25.centreMinus z j) = vnorm w p (Module25.centrePlus z k-Module25.centrePlus z j) := by
  rw [show Module25.centreMinus z k-Module25.centreMinus z j = -(Module25.centrePlus z k-Module25.centrePlus z j) by unfold Module25.centreMinus; ring]
  exact normalized_neg w p _

/-- The positive offset bound of lem:center-bounds, for the actual indices. -/
theorem indexed_offset_bound (a : ℕ) [Fact (Nat.Prime p)] {z : K} {j : ℕ}
    (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j) (hj' : 2*j < p^a)
    (hpval : WithZero.log (w (p : K)) ≠ 0) :
    0 < vnorm w p (Module25.centreMinus z j+2) ∧ vnorm w p (Module25.centreMinus z j+2) ≤ 2/((p : ℚ)-1) := by
  rw [(indexed_offsets_exact w p hz hj hj').1]
  obtain ⟨hpos, hle⟩ := power_root_bounds w p a (Module25.indexed_root_power hz j)
    (Module25.indexed_root_ne_one hz hj hj') hpval
  exact Module9.centre_offset_bound (p : ℚ) _ hpos hle

/-- The general centre-distance bound, with the half-range conditions proved sufficient. -/
theorem indexed_distance_bound (a : ℕ) [Fact (Nat.Prime p)] {z : K} {j k : ℕ}
    (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j) (hjk : j < k) (hk : 2*k < p^a)
    (hpval : WithZero.log (w (p : K)) ≠ 0) :
    vnorm w p (Module25.centrePlus z k-Module25.centrePlus z j) ≤ 2/((p : ℚ)-1) := by
  rw [indexed_distance_exact w p hz hj hjk hk]
  exact Module9.centre_distance_bound (p : ℚ) _ _
    (power_root_bounds w p a (Module25.indexed_root_power hz (k-j))
      (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)) hpval).2
    (power_root_bounds w p a (Module25.indexed_root_power hz (j+k))
      (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)) hpval).2
end Values


section Ternary
variable {K : Type*} [Field K]
variable (w : Valuation K ℚᵐ⁰)

/-- A nontrivial 3-power root not of order three has normalized value at most 1/6. -/
theorem ternary_large_order_bound (a : ℕ) {u : K} (hu : u^(3^a) = 1)
    (hu1 : u ≠ 1) (hu3 : u^3 ≠ 1) (hpval : WithZero.log (w (3 : K)) ≠ 0) :
    vnorm w 3 (1-u) ≤ 1/6 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨s, hs⟩ := Module24.primitive_prime_power_of_pow 3 a hu hu1
  cases s with
  | zero => exact (hu3 (by simpa using hs.pow_eq_one)).elim
  | succ s =>
    change normalizedOrder (w (3 : K)) (w (1-u)) ≤ 1/6
    have hv := normalized_root_any_field w 3 (s+1) hs hpval
    rw [show ((3 : ℕ) : K) = (3 : K) by norm_num] at hv
    rw [hv]
    have he : ((3^(s+1)*(3-1) : ℕ) : ℚ) = (3 : ℚ)^(s+1)*2 := by
      norm_num [Nat.cast_mul, Nat.cast_pow]
    rw [he, pow_succ]
    have h := Module9.power_ge_one 3 (by norm_num) s
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℚ) < 6)
    linarith

/-- The sharp ternary centre separation follows from the actual root orders. -/
theorem ternary_indexed_distance_bound (b : ℕ) {z : K} {j k : ℕ}
    (hz : IsPrimitiveRoot z (3^(b+1))) (hj : 0 < j) (hjk : j < k)
    (hk : 2*k < 3^(b+1)) (hpval : WithZero.log (w (3 : K)) ≠ 0) :
    vnorm w 3 (Module25.centrePlus z k-Module25.centrePlus z j) ≤ 2/3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu := Module25.indexed_root_power hz (k-j)
  have ht := Module25.indexed_root_power hz (j+k)
  have hu1 := hz.pow_ne_one_of_pos_of_lt (show k-j ≠ 0 by omega) (show k-j < 3^(b+1) by omega)
  have ht1 := hz.pow_ne_one_of_pos_of_lt (show j+k ≠ 0 by omega) (show j+k < 3^(b+1) by omega)
  have hnot : ¬ ((z^(k-j))^3 = 1 ∧ (z^(j+k))^3 = 1) := by
    intro h
    apply Module25.ternary_exponents_separated b j k hj hjk hk
    constructor
    · apply (Module25.ternary_cube_divisibility b (k-j)).1
      apply (hz.pow_eq_one_iff_dvd _).1
      rw [mul_comm 3 (k-j), pow_mul]
      exact h.1
    · apply (Module25.ternary_cube_divisibility b (j+k)).1
      apply (hz.pow_eq_one_iff_dvd _).1
      rw [mul_comm 3 (j+k), pow_mul]
      exact h.2
  have h1 := (power_root_bounds w 3 (b+1) hu hu1 hpval).2
  have h2 := (power_root_bounds w 3 (b+1) ht ht1 hpval).2
  change vnorm w 3 (1-z^(k-j)) ≤ 1/((3 : ℚ)-1) at h1
  change vnorm w 3 (1-z^(j+k)) ≤ 1/((3 : ℚ)-1) at h2
  rw [indexed_distance_exact w 3 hz hj hjk hk]
  apply Module9.ternary_distance_bound
  by_cases hc : (z^(k-j))^3 = 1
  · right
    exact ⟨ternary_large_order_bound w (b+1) ht ht1 (fun h => hnot ⟨hc,h⟩) hpval,
      by norm_num at h1; exact h1⟩
  · left
    exact ⟨ternary_large_order_bound w (b+1) hu hu1 hc hpval,
      by norm_num at h2; exact h2⟩
/-- The maximal offset occurs exactly at the unique order-three index. -/
theorem ternary_offset_eq_one (b : ℕ) {z : K} {j : ℕ}
    (hz : IsPrimitiveRoot z (3^(b+1))) (hj : 0 < j) (hh : 2*j < 3^(b+1))
    (hpval : WithZero.log (w (3 : K)) ≠ 0) :
    vnorm w 3 (Module25.centreMinus z j+2) = 1 ↔ j = 3^b := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu1 := Module25.indexed_root_ne_one hz hj hh
  rw [(indexed_offsets_exact w 3 hz hj hh).1]
  constructor
  · intro h
    apply (Module25.ternary_order_three_index b hz hj hh).1
    by_contra hc
    have hb := ternary_large_order_bound w (b+1) (Module25.indexed_root_power hz j) hu1 hc hpval
    linarith
  · intro h
    have hc := (Module25.ternary_order_three_index b hz hj hh).2 h
    have hp : IsPrimitiveRoot (z^j) 3 := by
      apply IsPrimitiveRoot.mk_of_lt _ (by decide) hc
      intro l hl hlt
      have hl' : l = 1 ∨ l = 2 := by omega
      rcases hl' with hl1 | hl2
      · simpa [hl1] using hu1
      · intro he
        have he' : (z^j)^2 = 1 := by simpa [hl2] using he
        have hf : z^j = 1 := by
          calc
            z^j = (z^j)^2*z^j := by rw [he', one_mul]
            _ = (z^j)^3 := by ring
            _ = 1 := hc
        exact hu1 hf
    have hp' : IsPrimitiveRoot (z^j) (3^(0+1)) := by simpa using hp
    change 2*normalizedOrder (w (3 : K)) (w (1-z^j)) = 1
    have hv := normalized_root_any_field w 3 0 hp' hpval
    rw [show ((3 : ℕ) : K) = (3 : K) by norm_num] at hv
    rw [hv]
    norm_num


end Ternary

section Valuations
variable {K : Type*} [Field K]
variable (w : Valuation K ℚᵐ⁰) (p : ℕ)

/-- A natural multiple of an element cannot increase its multiplicative value. -/
theorem nat_multiple_value_le (x : K) (n : ℕ) : w ((n : K)*x) ≤ w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact w.map_add_le ih le_rfl

/-- Rational integers are integral for the valuation. -/
theorem nat_value_le_one (n : ℕ) : w (n : K) ≤ 1 := by
  simpa only [mul_one, map_one] using nat_multiple_value_le w (1 : K) n

/-- Nonzero log at the prime forces its value strictly below one. -/
theorem prime_value_lt_one (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (p : K) < 1 := by
  apply lt_of_le_of_ne (nat_value_le_one w p)
  intro h
  exact hpval (by rw [h, WithZero.log_one])

/-- Two is a unit when the normalizing rational prime is odd. -/
theorem two_value_one (hodd : Odd p) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (2 : K) = 1 := by
  have h2le : w (2 : K) ≤ 1 := by
    have h := nat_value_le_one w 2
    norm_num at h
    exact h
  by_contra h2
  have h2lt := lt_of_le_of_ne h2le h2
  obtain ⟨m, hm⟩ := hodd
  have hrel : (1 : K) = (p : K) - (m : K)*2 := by
    have hn : p = m*2+1 := by omega
    have hcast : (p : K) = (m : K)*2+1 := by
      have hc := congrArg (fun n : ℕ => (n : K)) hn
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hc
    rw [hcast]
    ring
  have hmle := nat_multiple_value_le w (2 : K) m
  have hneg : w (-((m : K)*2)) ≤ w (2 : K) := by rw [w.map_neg]; exact hmle
  have hle : w (1 : K) ≤ max (w (p : K)) (w (2 : K)) := by
    rw [hrel, sub_eq_add_neg]
    exact w.map_add_le (le_max_left _ _) (hneg.trans (le_max_right _ _))
  rw [map_one] at hle
  exact (not_lt_of_ge hle) (max_lt_iff.mpr ⟨prime_value_lt_one w p hpval, h2lt⟩)

/-- A nontrivial p-power root differs from one by a nonunit. -/
theorem root_difference_lt_one (a : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : u^(p^a) = 1) (hu1 : u ≠ 1) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (1-u) < 1 := by
  have hN : p^a ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  have hw := PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation.root_value_one w hN hu
  have hle : w (1-u) ≤ 1 := by
    rw [sub_eq_add_neg]
    apply w.map_add_le
    · rw [map_one]
    · rw [w.map_neg, hw]
  apply lt_of_le_of_ne hle
  intro he
  obtain ⟨s, hs⟩ := Module24.primitive_prime_power_of_pow p a hu hu1
  have hp := PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation.prime_value_as_root_power w p s hs
  rw [he, one_pow] at hp
  exact hpval (by rw [hp, WithZero.log_one])

/-- The opposite root offset is a unit. -/
theorem root_sum_value_one (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p) {u : K}
    (hu : u^(p^a) = 1) (hu1 : u ≠ 1) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (1+u) = 1 := by
  have hw := PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation.root_value_one w (pow_ne_zero a (Fact.out : Nat.Prime p).ne_zero) hu
  have hle : w (1+u) ≤ 1 := w.map_add_le (by rw [map_one]) hw.le
  by_contra he
  have hsum : w (2 : K) ≤ max (w (1+u)) (w (1-u)) := by
    rw [show (2 : K) = (1+u)+(1-u) by ring]
    exact w.map_add_le (le_max_left _ _) (le_max_right _ _)
  rw [two_value_one w p hodd hpval] at hsum
  exact (not_lt_of_ge hsum) (max_lt_iff.mpr ⟨lt_of_le_of_ne hle he,
    root_difference_lt_one w p a hu hu1 hpval⟩)

/-- The other offset at a positive centre has multiplicative value one. -/
theorem opposite_plus_value (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (Module25.centrePlus z j+2) = 1 := by
  have hz0 := hz.ne_zero (show p^a ≠ 0 by omega)
  have hu0 := pow_ne_zero j hz0
  have hw := PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation.root_value_one w (show p^a ≠ 0 by omega) (Module25.indexed_root_power hz j)
  have hs := root_sum_value_one w p a hodd (Module25.indexed_root_power hz j)
    (Module25.indexed_root_ne_one hz hj hh) hpval
  rw [show Module25.centrePlus z j+2 = (1+z^j)^2*(z^j)⁻¹ by
    unfold Module25.centrePlus
    have h := mul_inv_cancel₀ hu0
    linear_combination -(2+z^j)*h]
  rw [map_mul, map_pow, hs, one_pow, one_mul, inverse_unit_value w hu0 hw]

/-- The corresponding other offset at a negative centre is also a unit. -/
theorem opposite_minus_value (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    w (Module25.centreMinus z j-2) = 1 := by
  rw [show Module25.centreMinus z j-2 = -(Module25.centrePlus z j+2) by
    unfold Module25.centreMinus; ring, w.map_neg]
  exact opposite_plus_value w p a hodd hz hj hh hpval

/-- The square minus four has exactly the close-offset order. -/
theorem centre_square_order (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    vnorm w p ((Module25.centrePlus z j)^2-4) =
      2*vnorm w p (1-z^j) := by
  have ho := opposite_plus_value w p a hodd hz hj hh hpval
  have he := indexed_offsets_exact w p hz hj hh
  have hu0 := pow_ne_zero j (hz.ne_zero (show p^a ≠ 0 by omega))
  have hdiff := Module26.difference_ne_zero (z^j) hu0 (Module26.indexed_square_ne_one hz hj hh)
  have hsq : (Module25.centrePlus z j)^2-4 ≠ 0 := by
    unfold Module25.centrePlus
    rw [Module9.centre_square_factor (z^j) hu0]
    exact pow_ne_zero _ hdiff
  have hp : Module25.centrePlus z j-2 ≠ 0 := by
    intro h
    apply hsq
    rw [show (Module25.centrePlus z j)^2-4 =
      (Module25.centrePlus z j-2)*(Module25.centrePlus z j+2) by ring, h, zero_mul]
  have hm : Module25.centrePlus z j+2 ≠ 0 := by
    intro h
    rw [h, map_zero] at ho
    exact zero_ne_one ho
  rw [show (Module25.centrePlus z j)^2-4 =
    (Module25.centrePlus z j-2)*(Module25.centrePlus z j+2) by ring]
  unfold vnorm
  rw [normalized_mul w p _ _ hp hm]
  rw [normalized_unit w p ho, add_zero]
  exact he.2

/-- The square of the negative centre is the same square. -/
theorem negative_centre_square_order (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    vnorm w p ((Module25.centreMinus z j)^2-4) =
      2*vnorm w p (1-z^j) := by
  rw [Module25.centreMinus, neg_sq]
  exact centre_square_order w p a hodd hz hj hh hpval

/-- The normalized order of a power of the prime. -/
theorem prime_power_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (hpval : WithZero.log (w (p : K)) ≠ 0) :
    vnorm w p ((p : K)^a) = (a : ℚ) := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hprime : vnorm w p (p : K) = 1 := by
    unfold vnorm normalizedOrder
    exact div_self (hpval)
  induction a with
  | zero => simp [vnorm, normalizedOrder]
  | succ a ih =>
    rw [pow_succ]
    have hm : vnorm w p ((p : K)^a*(p : K)) =
      vnorm w p ((p : K)^a)+vnorm w p (p : K) :=
      normalized_mul w p _ _ (pow_ne_zero a hp0) hp0
    rw [hm, ih, hprime, Nat.cast_succ]

/-- Apply valuations to either signed quadratic coefficient product. -/
theorem coefficient_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (c h : K)
    (hpval : WithZero.log (w (p : K)) ≠ 0)
    (hprod : h*(c^2-4) = ((p : K)^a)^2 ∨ h*(c^2-4) = -((p : K)^a)^2) :
    vnorm w p h = 2*(a : ℚ)-vnorm w p (c^2-4) := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hpow0 : ((p : K)^a)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp0)
  have hnonzero : h*(c^2-4) ≠ 0 := by
    rcases hprod with he | he
    · rw [he]; exact hpow0
    · rw [he]; exact neg_ne_zero.mpr hpow0
  have hmul : vnorm w p (h*(c^2-4)) =
    vnorm w p h+vnorm w p (c^2-4) :=
    normalized_mul w p h (c^2-4)
      (fun he => hnonzero (by rw [he, zero_mul])) (fun he => hnonzero (by rw [he, mul_zero]))
  have hsq : vnorm w p (((p : K)^a)^2) = 2*(a : ℚ) := by
    rw [← pow_mul, prime_power_order w p (a*2) hpval]
    push_cast
    ring
  have hvalue : vnorm w p (h*(c^2-4)) = 2*(a : ℚ) := by
    rcases hprod with he | he
    · rw [he, hsq]
    · rw [he]
      exact (normalized_neg w p _).trans hsq
  linarith

/-- The actual positive quadratic factor has the manuscript's exact order. -/
theorem positive_quadratic_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    ∃ H : Polynomial K, Module26.D K (p^a)-C 2 = (X-C (Module25.centrePlus z j))^2*H ∧
      vnorm w p (H.eval (Module25.centrePlus z j)) =
        2*(a : ℚ)-2*vnorm w p (1-z^j) := by
  obtain ⟨H, hH, hc⟩ := Module26.positive_centre_factor hz hj hh
  refine ⟨H, hH, ?_⟩
  rw [Nat.cast_pow] at hc
  rw [coefficient_order w p a _ _ hpval (Or.inl hc), centre_square_order w p a hodd hz hj hh hpval]

/-- The actual negative quadratic factor has the manuscript's exact order. -/
theorem negative_quadratic_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    ∃ H : Polynomial K, Module26.D K (p^a)+C 2 = (X-C (Module25.centreMinus z j))^2*H ∧
      vnorm w p (H.eval (Module25.centreMinus z j)) =
        2*(a : ℚ)-2*vnorm w p (1-z^j) := by
  obtain ⟨H, hH, hc⟩ := Module26.negative_centre_factor hz (hodd.pow : Odd (p^a)) hj hh
  refine ⟨H, hH, ?_⟩
  rw [Nat.cast_pow] at hc
  rw [coefficient_order w p a _ _ hpval (Or.inr hc), negative_centre_square_order w p a hodd hz hj hh hpval]


/-- Equation eq:H-valuation for any positive-centre quadratic factor. -/
theorem positive_factor_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0)
    (H : Polynomial K) (hH : Module26.D K (p^a)-C 2 = (X-C (Module25.centrePlus z j))^2*H) :
    vnorm w p (H.eval (Module25.centrePlus z j)) =
      2*(a : ℚ)-2*vnorm w p (1-z^j) := by
  obtain ⟨J, hJ, hv⟩ := positive_quadratic_order w p a hodd hz hj hh hpval
  rw [Module27.factor_value_unique _ H J _ hH hJ]
  exact hv

/-- Equation eq:H-valuation for any negative-centre quadratic factor. -/
theorem negative_factor_order [CharZero K] (a : ℕ) [Fact (Nat.Prime p)] (hodd : Odd p)
    {z : K} {j : ℕ} (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j)
    (hh : 2*j < p^a) (hpval : WithZero.log (w (p : K)) ≠ 0)
    (H : Polynomial K) (hH : Module26.D K (p^a)+C 2 = (X-C (Module25.centreMinus z j))^2*H) :
    vnorm w p (H.eval (Module25.centreMinus z j)) =
      2*(a : ℚ)-2*vnorm w p (1-z^j) := by
  obtain ⟨J, hJ, hv⟩ := negative_quadratic_order w p a hodd hz hj hh hpval
  rw [Module27.factor_value_unique _ H J _ hH hJ]
  exact hv

end Valuations


variable {K : Type*} [Field K] [CharZero K]
variable (w : Valuation K ℚᵐ⁰)

theorem center_bounds (p a : ℕ) [Fact (Nat.Prime p)]
    {z : K} (hz : IsPrimitiveRoot z (p^a))
    (hpv : WithZero.log (w (p : K)) ≠ 0) :
    (∀ j : ℕ, 0 < j → 2*j < p^a →
      vnorm w p (Module25.centreMinus z j+2) =
        2*vnorm w p (1-z^j) ∧
      vnorm w p (Module25.centrePlus z j-2) =
        2*vnorm w p (1-z^j) ∧
      0 < 2*vnorm w p (1-z^j) ∧
      2*vnorm w p (1-z^j) ≤ 2/((p : ℚ)-1)) ∧
    (∀ j k : ℕ, 0 < j → j < k → 2*k < p^a →
      vnorm w p (Module25.centrePlus z k-Module25.centrePlus z j) =
        vnorm w p (1-z^(k-j)) + vnorm w p (1-z^(j+k)) ∧
      vnorm w p (Module25.centreMinus z k-Module25.centreMinus z j) =
        vnorm w p (Module25.centrePlus z k-Module25.centrePlus z j) ∧
      vnorm w p (Module25.centrePlus z k-Module25.centrePlus z j) ≤
        2/((p : ℚ)-1)) := by
  constructor
  · intro j hj hh
    obtain ⟨hm,hp⟩ := indexed_offsets_exact w p hz hj hh
    obtain ⟨hpos,hle⟩ := indexed_offset_bound w p a hz hj hh hpv
    rw [hm] at hpos hle
    exact ⟨hm,hp,hpos,hle⟩
  · intro j k hj hjk hk
    exact ⟨indexed_distance_exact w p hz hj hjk hk,
      signed_distance_eq w p z j k,
      indexed_distance_bound w p a hz hj hjk hk hpv⟩

theorem quadratic_coeff (p a : ℕ) [Fact (Nat.Prime p)] (ho : Odd p)
    {z : K} (hz : IsPrimitiveRoot z (p^a))
    (hpv : WithZero.log (w (p : K)) ≠ 0)
    (j : ℕ) (hj : 0 < j) (hh : 2*j < p^a) :
    (∀ H : Polynomial K,
      Module26.D K (p^a)+C 2 = (X-C (Module25.centreMinus z j))^2*H →
      vnorm w p (H.eval (Module25.centreMinus z j)) =
        2*(a : ℚ)-2*vnorm w p (1-z^j)) ∧
    (∀ H : Polynomial K,
      Module26.D K (p^a)-C 2 = (X-C (Module25.centrePlus z j))^2*H →
      vnorm w p (H.eval (Module25.centrePlus z j)) =
        2*(a : ℚ)-2*vnorm w p (1-z^j)) := by
  exact ⟨fun H hH => negative_factor_order w p a ho hz hj hh hpv H hH,
    fun H hH => positive_factor_order w p a ho hz hj hh hpv H hH⟩

theorem ternary_centers (b : ℕ) {z : K} (hz : IsPrimitiveRoot z (3^(b+1)))
    (hpv : WithZero.log (w (3 : K)) ≠ 0) :
    (∀ j : ℕ, 0 < j → 2*j < 3^(b+1) →
      0 < vnorm w 3 (Module25.centreMinus z j+2) ∧
      vnorm w 3 (Module25.centreMinus z j+2) ≤ 1 ∧
      (vnorm w 3 (Module25.centreMinus z j+2) = 1 ↔ j = 3^b)) ∧
    (∀ j k : ℕ, 0 < j → j < k → 2*k < 3^(b+1) →
      vnorm w 3 (Module25.centrePlus z k-Module25.centrePlus z j) ≤ 2/3 ∧
      vnorm w 3 (Module25.centreMinus z k-Module25.centreMinus z j) ≤ 2/3) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · intro j hj hh
    obtain ⟨hpos,hle⟩ := indexed_offset_bound w 3 (b+1) hz hj hh hpv
    refine ⟨hpos,?_,ternary_offset_eq_one w b hz hj hh hpv⟩
    norm_num at hle
    exact hle
  · intro j k hj hjk hk
    have h := ternary_indexed_distance_bound w b hz hj hjk hk hpv
    exact ⟨h,(signed_distance_eq w 3 z j k).trans_le h⟩


/-- The complete conjunction of the ternary-centres lemma, in the
normalized discrete-valued setting. The ordered pair of indices suffices
since interchanging them negates the differences without changing their
valuation. Transport to the prescribed algebraic-closure valuation is
tracked separately. -/
theorem ternary_centers_assembled (b : ℕ) {z : K}
    (hz : IsPrimitiveRoot z (3^(b+1)))
    (hpv : WithZero.log (w (3 : K)) ≠ 0) :
    (∀ j : ℕ, 0 < j → 2*j < 3^(b+1) →
      vnorm w 3 (Module25.centreMinus z j+2) =
        2*vnorm w 3 (1-z^j) ∧
      vnorm w 3 (Module25.centrePlus z j-2) =
        2*vnorm w 3 (1-z^j) ∧
      0 < 2*vnorm w 3 (1-z^j) ∧
      2*vnorm w 3 (1-z^j) ≤ 1 ∧
      (2*vnorm w 3 (1-z^j) = 1 ↔ j = 3^b)) ∧
    (∀ j k : ℕ, 0 < j → j < k → 2*k < 3^(b+1) →
      vnorm w 3 (Module25.centrePlus z k-Module25.centrePlus z j) =
        vnorm w 3 (1-z^(k-j)) + vnorm w 3 (1-z^(j+k)) ∧
      vnorm w 3 (Module25.centreMinus z k-Module25.centreMinus z j) =
        vnorm w 3 (Module25.centrePlus z k-Module25.centrePlus z j) ∧
      vnorm w 3 (Module25.centrePlus z k-Module25.centrePlus z j) ≤ 2/3 ∧
      vnorm w 3 (Module25.centreMinus z k-Module25.centreMinus z j) ≤ 2/3) ∧
    (∀ j : ℕ, 0 < j → 2*j < 3^(b+1) →
      (∀ H : Polynomial K,
        Module26.D K (3^(b+1))+C 2 = (X-C (Module25.centreMinus z j))^2*H →
        vnorm w 3 (H.eval (Module25.centreMinus z j)) =
          2*((b+1 : ℕ) : ℚ)-2*vnorm w 3 (1-z^j)) ∧
      (∀ H : Polynomial K,
        Module26.D K (3^(b+1))-C 2 = (X-C (Module25.centrePlus z j))^2*H →
        vnorm w 3 (H.eval (Module25.centrePlus z j)) =
          2*((b+1 : ℕ) : ℚ)-2*vnorm w 3 (1-z^j))) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc := center_bounds w 3 (b+1) hz hpv
  have ht := ternary_centers w b hz hpv
  refine ⟨?_, ?_, ?_⟩
  · intro j hj hh
    obtain ⟨hm,hp,_,_⟩ := hc.1 j hj hh
    obtain ⟨hpos,hle,heq⟩ := ht.1 j hj hh
    rw [hm] at hpos hle heq
    exact ⟨hm,hp,hpos,hle,heq⟩
  · intro j k hj hjk hk
    obtain ⟨he,hs,_⟩ := hc.2 j k hj hjk hk
    obtain ⟨hp,hm⟩ := ht.2 j k hj hjk hk
    exact ⟨he,hs,hp,hm⟩
  · intro j hj hh
    exact quadratic_coeff w 3 (b+1) (by decide) hz hpv j hj hh


/-- With the manuscript normalization v_p(p)=1, the ratio convention is
exactly the additive valuation -log on nonzero elements. -/
theorem vnorm_eq_additive (p : ℕ) (x : K)
    (hn : -WithZero.log (w (p : K)) = 1) :
    vnorm w p x = -WithZero.log (w x) := by
  have hp : WithZero.log (w (p : K)) = -1 := by linarith
  rw [vnorm, normalizedOrder, hp, div_neg, div_one]


/-- The manuscript terminal depth estimates at either cusp, with the
actual cyclotomic centre valuation rather than an assumed positive
parameter. This is the numerical estimate; identification with the
actual twin-root depths uses the separate cusp-splitting propositions. -/
theorem terminal_depth_large (p a : ℕ) [Fact (Nat.Prime p)]
    {z : K} (hz : IsPrimitiveRoot z (p^a))
    (hpv : WithZero.log (w (p : K)) ≠ 0)
    (hp : 5 ≤ p) (xi : ℚ) (cusp : Bool)
    (hk : 2*(a : ℚ)+1 ≤ vnorm w p (if cusp then 1-(xi : K) else (xi : K))) :
    ∀ j : ℕ, 0 < j → 2*j < p^a →
      2/((p : ℚ)-1) <
        (vnorm w p (if cusp then 1-(xi : K) else (xi : K)) -
          2*(a : ℚ)+2*vnorm w p (1-z^j))/2 := by
  intro j hj hh
  have he := (center_bounds w p a hz hpv).1 j hj hh
  have hpos : 0 < 2*vnorm w p (1-z^j) := he.2.2.1
  have hp' : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hd : 0 < (p : ℚ)-1 := by linarith
  have hb : 2/((p : ℚ)-1) ≤ (1/2 : ℚ) := by
    apply (div_le_iff₀ hd).2
    linarith
  linarith

theorem terminal_depth_ternary (a : ℕ) {z : K}
    (hz : IsPrimitiveRoot z (3^a))
    (hpv : WithZero.log (w (3 : K)) ≠ 0)
    (xi : ℚ) (cusp : Bool)
    (hk : 2*(a : ℚ)+2 ≤ vnorm w 3 (if cusp then 1-(xi : K) else (xi : K))) :
    ∀ j : ℕ, 0 < j → 2*j < 3^a →
      1 < (vnorm w 3 (if cusp then 1-(xi : K) else (xi : K)) -
        2*(a : ℚ)+2*vnorm w 3 (1-z^j))/2 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro j hj hh
  have he := (center_bounds w 3 a hz hpv).1 j hj hh
  have hpos : 0 < 2*vnorm w 3 (1-z^j) := he.2.2.1
  linarith

end
end PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation

#print axioms PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation.center_bounds
#print axioms PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation.quadratic_coeff
#print axioms PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation.ternary_centers_assembled
#print axioms PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation.vnorm_eq_additive

#print axioms PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation.terminal_depth_large
#print axioms PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation.terminal_depth_ternary
