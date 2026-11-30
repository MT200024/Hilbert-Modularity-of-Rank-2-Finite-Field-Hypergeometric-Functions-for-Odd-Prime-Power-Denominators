import PaperIIClean.CyclotomicAdicValuation
import PaperIIClean.CyclotomicCentreBounds
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic

/-!
Paper II: lem:cyclotomic-local-facts, eq:root-unity-valuation,
lem:center-bounds and eq:center-distance.
Compute the valuation of any nontrivial p-power root in the same
valued field, using the cyclotomic product at 1. No comparison of
separate local completions is assumed.
-/
namespace PaperIIClean.Module24

open NumberField IsDedekindDomain WithZero
open scoped BigOperators
noncomputable section

section RootValues
variable {K : Type*} [Field K]
variable (w : Valuation K ℤᵐ⁰)

/-- A root of unity has multiplicative valuation one. -/
theorem root_value_one {u : K} {n : ℕ} (hn : n ≠ 0) (hu : u^n = 1) :
    w u = 1 := by
  have hpow : w u ^ n = 1 := by rw [← map_pow, hu, map_one]
  have hne : w u ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hpow
    exact zero_ne_one hpow
  have hlog := congrArg (WithZero.log : ℤᵐ⁰ → ℤ) hpow
  rw [WithZero.log_pow, WithZero.log_one, nsmul_eq_mul] at hlog
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hl : WithZero.log (w u) = 0 := (mul_eq_zero.mp hlog).resolve_left hn'
  calc
    w u = WithZero.exp (WithZero.log (w u)) := (WithZero.exp_log hne).symm
    _ = 1 := by rw [hl, WithZero.exp_zero]

/-- Powers cannot increase the multiplicative valuation of a root difference. -/
theorem power_difference_le {u : K} (hu : w u = 1) (i : ℕ) :
    w (1-u^i) ≤ w (1-u) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 1-u^(i+1) = (1-u^i)+u^i*(1-u) by rw [pow_succ]; ring]
    apply w.map_add_le ih
    rw [map_mul, map_pow, hu, one_pow, one_mul]

/-- All primitive roots of a given positive order give the same value at 1. -/
theorem primitive_difference_eq {n : ℕ} (hn : 0 < n) {u v : K}
    (hu : IsPrimitiveRoot u n) (hv : IsPrimitiveRoot v n) :
    w (1-u) = w (1-v) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, _, hi⟩ := hu.eq_pow_of_pow_eq_one hv.pow_eq_one
  obtain ⟨j, _, hj⟩ := hv.eq_pow_of_pow_eq_one hu.pow_eq_one
  apply le_antisymm
  · calc
      w (1-u) = w (1-v^j) := by rw [hj]
      _ ≤ w (1-v) := power_difference_le w (root_value_one w hn.ne' hv.pow_eq_one) j
  · calc
      w (1-v) = w (1-u^i) := by rw [hi]
      _ ≤ w (1-u) := power_difference_le w (root_value_one w hn.ne' hu.pow_eq_one) i

/-- The prime-power cyclotomic product at 1 is exactly p. -/
theorem primitive_product_at_one (p s : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : IsPrimitiveRoot u (p^(s+1))) :
    (∏ z ∈ primitiveRoots (p^(s+1)) K, (1-z)) = (p : K) := by
  classical
  have h := Polynomial.eval_one_cyclotomic_prime_pow (R := K) (p := p) s
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hu] at h
  simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] using h

/-- Apply the actual valuation to the cyclotomic product. -/
theorem prime_value_as_root_power (p s : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : IsPrimitiveRoot u (p^(s+1))) :
    w (p : K) = w (1-u) ^ (p^s*(p-1)) := by
  classical
  have hp := (Fact.out : Nat.Prime p).pos
  have hn : 0 < p^(s+1) := pow_pos hp _
  calc
    w (p : K) = w (∏ z ∈ primitiveRoots (p^(s+1)) K, (1-z)) := by
      rw [primitive_product_at_one p s hu]
    _ = ∏ z ∈ primitiveRoots (p^(s+1)) K, w (1-z) := map_prod w _ _
    _ = ∏ _z ∈ primitiveRoots (p^(s+1)) K, w (1-u) := by
      apply Finset.prod_congr rfl
      intro z hz
      exact primitive_difference_eq w hn ((mem_primitiveRoots hn).mp hz) hu
    _ = w (1-u) ^ (p^s*(p-1)) := by
      rw [Finset.prod_const, hu.card_primitiveRoots,
        Nat.totient_prime_pow_succ (Fact.out : Nat.Prime p)]

/-- The normalized order formula holds even if the field is larger than Q(zeta). -/
theorem normalized_root_any_field (p s : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : IsPrimitiveRoot u (p^(s+1))) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    Module23.normalizedOrder (w (p : K)) (w (1-u)) =
      1 / ((p^s*(p-1) : ℕ) : ℚ) := by
  have hlog := congrArg (WithZero.log : ℤᵐ⁰ → ℤ) (prime_value_as_root_power w p s hu)
  rw [WithZero.log_pow, nsmul_eq_mul] at hlog
  have hd : (p^s*(p-1) : ℕ) ≠ 0 := by
    have hp := (Fact.out : Nat.Prime p).two_le
    exact mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
  have hdq : ((p^s*(p-1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hd
  have hpq : ((WithZero.log (w (p : K)) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hpval
  have hq : ((WithZero.log (w (p : K)) : ℤ) : ℚ) =
      ((p^s*(p-1) : ℕ) : ℚ) * ((WithZero.log (w (1-u)) : ℤ) : ℚ) := by
    exact_mod_cast hlog
  unfold Module23.normalizedOrder
  apply (div_eq_div_iff hpq hdq).2
  rw [one_mul]
  exact (mul_comm _ _).trans hq.symm

/-- Exact root valuation gives the positive upper bound used for centres. -/
theorem normalized_root_bounds (p s : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : IsPrimitiveRoot u (p^(s+1))) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    0 < Module23.normalizedOrder (w (p : K)) (w (1-u)) ∧
    Module23.normalizedOrder (w (p : K)) (w (1-u)) ≤ 1 / ((p : ℚ)-1) := by
  rw [normalized_root_any_field w p s hu hpval]
  have hp := (Fact.out : Nat.Prime p).two_le
  have hpq : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (show 1 < p by omega)
  have hcast : ((p^s*(p-1) : ℕ) : ℚ) = (p : ℚ)^s*((p : ℚ)-1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
  rw [hcast]
  exact Module9.root_unity_value_bound (p : ℚ) hpq s

/-- Nontrivial p-power roots have positive prime-power order. -/
theorem primitive_prime_power_of_pow (p a : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : u^(p^a) = 1) (hu1 : u ≠ 1) :
    ∃ s : ℕ, IsPrimitiveRoot u (p^(s+1)) := by
  have hd : orderOf u ∣ p^a := orderOf_dvd_of_pow_eq_one hu
  have h : ∃ i ≤ a, orderOf u = p^i := by
    exact (Nat.dvd_prime_pow (Fact.out : Nat.Prime p)).mp hd
  obtain ⟨i, _, hi⟩ := h
  cases i with
  | zero =>
    have ho : orderOf u = 1 := by simpa using hi
    exact (hu1 (orderOf_eq_one_iff.mp ho)).elim
  | succ i =>
    refine ⟨i, ?_⟩
    rw [← hi]
    exact IsPrimitiveRoot.orderOf u

/-- A nontrivial root whose order divides p^a satisfies the uniform bound. -/
theorem power_root_bounds (p a : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : u^(p^a) = 1) (hu1 : u ≠ 1) (hpval : WithZero.log (w (p : K)) ≠ 0) :
    0 < Module23.normalizedOrder (w (p : K)) (w (1-u)) ∧
    Module23.normalizedOrder (w (p : K)) (w (1-u)) ≤ 1 / ((p : ℚ)-1) := by
  obtain ⟨s, hs⟩ := primitive_prime_power_of_pow p a hu hu1
  exact normalized_root_bounds w p s hs hpval

end RootValues

section NormalizedCentre
variable {K : Type*} [Field K]
variable (w : Valuation K ℤᵐ⁰) (p : ℕ)

/-- The rational normalization is additive on products of nonzero elements. -/
theorem normalized_mul (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    Module23.normalizedOrder (w (p : K)) (w (x*y)) =
      Module23.normalizedOrder (w (p : K)) (w x) +
      Module23.normalizedOrder (w (p : K)) (w y) := by
  unfold Module23.normalizedOrder
  rw [map_mul, WithZero.log_mul (w.ne_zero_iff.mpr hx) (w.ne_zero_iff.mpr hy), Int.cast_add, add_div]

/-- Changing the sign of a field element preserves the normalized order. -/
theorem normalized_neg (x : K) :
    Module23.normalizedOrder (w (p : K)) (w (-x)) =
      Module23.normalizedOrder (w (p : K)) (w x) := by rw [w.map_neg]

/-- A unit with multiplicative valuation one has normalized order zero. -/
theorem normalized_unit {x : K} (hx : w x = 1) :
    Module23.normalizedOrder (w (p : K)) (w x) = 0 := by
  simp [Module23.normalizedOrder, hx]

/-- The inverse of a root of unity also has multiplicative value one. -/
theorem inverse_unit_value {x : K} (hx : x ≠ 0) (hw : w x = 1) : w x⁻¹ = 1 := by
  have h := congrArg (fun y : K => w y) (mul_inv_cancel₀ hx)
  rw [map_mul, hw, one_mul, map_one] at h
  exact h

/-- Actual valuation identity for a symmetric centre, with the root order as input. -/
theorem centre_offset_exact {u : K} {n : ℕ} (hn : n ≠ 0)
    (hu : u^n = 1) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    Module23.normalizedOrder (w (p : K)) (w (2-u-u⁻¹)) =
      2*Module23.normalizedOrder (w (p : K)) (w (1-u)) := by
  apply Module9.centre_offset_value (fun x => Module23.normalizedOrder (w (p : K)) (w x))
    (normalized_mul w p) u hu0 hu1
  apply normalized_unit w p
  rw [w.map_neg, inverse_unit_value w hu0 (root_value_one w hn hu)]

/-- The bound for either sign of a centre, for a nontrivial p-power root. -/
theorem centre_offset_bound (a : ℕ) [Fact (Nat.Prime p)] {u : K}
    (hu : u^(p^a) = 1) (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (hpval : WithZero.log (w (p : K)) ≠ 0) :
    0 < Module23.normalizedOrder (w (p : K)) (w (2-u-u⁻¹)) ∧
    Module23.normalizedOrder (w (p : K)) (w (2-u-u⁻¹)) ≤ 2 / ((p : ℚ)-1) := by
  have hp := (Fact.out : Nat.Prime p).ne_zero
  rw [centre_offset_exact w p (pow_ne_zero a hp) hu hu0 hu1]
  obtain ⟨hpos, hle⟩ := power_root_bounds w p a hu hu1 hpval
  exact Module9.centre_offset_bound (p : ℚ) _ hpos hle

/-- The actual valuation of the difference of two distinct symmetric centres. -/
theorem centre_distance_exact {u v : K} {n : ℕ} (hn : n ≠ 0)
    (hv : v^n = 1) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hr : u/v ≠ 1) (hs : u⁻¹*v⁻¹ ≠ 1) :
    Module23.normalizedOrder (w (p : K)) (w ((u+u⁻¹)-(v+v⁻¹))) =
      Module23.normalizedOrder (w (p : K)) (w (1-u/v)) +
      Module23.normalizedOrder (w (p : K)) (w (1-u⁻¹*v⁻¹)) := by
  have hrel : u = v*(u/v) := by
    rw [mul_comm v (u/v)]
    exact (div_mul_cancel₀ u hv0).symm
  apply Module9.centre_distance_value (fun x => Module23.normalizedOrder (w (p : K)) (w x))
    (normalized_mul w p) u v (u/v) (u⁻¹*v⁻¹) hu0 hv0 hr hs hrel rfl
  apply normalized_unit w p
  rw [w.map_neg, root_value_one w hn hv]

/-- Distinct roots, not inverses of one another, give the uniform centre separation bound. -/
theorem centre_distance_bound (a : ℕ) [Fact (Nat.Prime p)] {u v : K}
    (hu : u^(p^a) = 1) (hv : v^(p^a) = 1)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (huv' : u*v ≠ 1)
    (hpval : WithZero.log (w (p : K)) ≠ 0) :
    Module23.normalizedOrder (w (p : K)) (w ((u+u⁻¹)-(v+v⁻¹))) ≤ 2/((p : ℚ)-1) := by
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

section Completion
variable (p b : ℕ) [Fact (Nat.Prime p)]
variable {K : Type*} [Field K] [NumberField K]
variable [hC : IsCyclotomicExtension {p^(b+1)} ℚ K]
variable {z : K} (hz : IsPrimitiveRoot z (p^(b+1)))
variable (v : HeightOneSpectrum (RingOfIntegers K))
variable [hOver : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
include hC hOver hz

/-- Nonzero logarithm of the rational prime's actual discrete value. -/
theorem prime_log_nonzero : WithZero.log (v.valuation K (p : K)) ≠ 0 := by
  rw [Module23.field_prime_value p b hz v, WithZero.log_exp]
  have hp := (Fact.out : Nat.Prime p).two_le
  have he : (p^b*(p-1) : ℕ) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
  exact neg_ne_zero.mpr (by exact_mod_cast he)

/-- All primitive roots of smaller or equal p-power order in the ambient cyclotomic field. -/
theorem ambient_field_normalized_root (s : ℕ) {u : K}
    (hu : IsPrimitiveRoot u (p^(s+1))) :
    Module23.normalizedOrder (v.valuation K (p : K)) (v.valuation K (1-u)) =
      1 / ((p^s*(p-1) : ℕ) : ℚ) :=
  normalized_root_any_field (v.valuation K) p s hu (prime_log_nonzero p b hz v)

/-- The same formula in the actual completion of the ambient field. -/
theorem ambient_completion_normalized_root (s : ℕ) {u : K}
    (hu : IsPrimitiveRoot u (p^(s+1))) :
    Module23.normalizedOrder (Valued.v ((p : K) : v.adicCompletion K))
      (Valued.v ((1-u : K) : v.adicCompletion K)) =
      1 / ((p^s*(p-1) : ℕ) : ℚ) := by
  rw [HeightOneSpectrum.adicCompletion.valued_coe,
    HeightOneSpectrum.adicCompletion.valued_coe]
  exact ambient_field_normalized_root p b hz v s hu

/-- Centre-offset bound in the actual cyclotomic field valuation. -/
theorem ambient_centre_offset_bound {u : K}
    (hu : u^(p^(b+1)) = 1) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    0 < Module23.normalizedOrder (v.valuation K (p : K)) (v.valuation K (2-u-u⁻¹)) ∧
    Module23.normalizedOrder (v.valuation K (p : K)) (v.valuation K (2-u-u⁻¹)) ≤ 2/((p : ℚ)-1) :=
  centre_offset_bound (v.valuation K) p (b+1) hu hu0 hu1 (prime_log_nonzero p b hz v)

/-- Centre-distance bound in the actual cyclotomic field valuation. -/
theorem ambient_centre_distance_bound {u t : K}
    (hu : u^(p^(b+1)) = 1) (ht : t^(p^(b+1)) = 1)
    (hu0 : u ≠ 0) (ht0 : t ≠ 0) (hut : u ≠ t) (hut' : u*t ≠ 1) :
    Module23.normalizedOrder (v.valuation K (p : K))
      (v.valuation K ((u+u⁻¹)-(t+t⁻¹))) ≤ 2/((p : ℚ)-1) :=
  centre_distance_bound (v.valuation K) p (b+1) hu ht hu0 ht0 hut hut'
    (prime_log_nonzero p b hz v)

end Completion
end
end PaperIIClean.Module24

#print axioms PaperIIClean.Module24.root_value_one
#print axioms PaperIIClean.Module24.power_difference_le
#print axioms PaperIIClean.Module24.primitive_difference_eq
#print axioms PaperIIClean.Module24.primitive_product_at_one
#print axioms PaperIIClean.Module24.prime_value_as_root_power
#print axioms PaperIIClean.Module24.normalized_root_any_field
#print axioms PaperIIClean.Module24.normalized_root_bounds
#print axioms PaperIIClean.Module24.primitive_prime_power_of_pow
#print axioms PaperIIClean.Module24.power_root_bounds
#print axioms PaperIIClean.Module24.normalized_mul
#print axioms PaperIIClean.Module24.normalized_neg
#print axioms PaperIIClean.Module24.normalized_unit
#print axioms PaperIIClean.Module24.inverse_unit_value
#print axioms PaperIIClean.Module24.centre_offset_exact
#print axioms PaperIIClean.Module24.centre_offset_bound
#print axioms PaperIIClean.Module24.centre_distance_exact
#print axioms PaperIIClean.Module24.centre_distance_bound
#print axioms PaperIIClean.Module24.prime_log_nonzero
#print axioms PaperIIClean.Module24.ambient_field_normalized_root
#print axioms PaperIIClean.Module24.ambient_completion_normalized_root
#print axioms PaperIIClean.Module24.ambient_centre_offset_bound
#print axioms PaperIIClean.Module24.ambient_centre_distance_bound

/-! Manuscript lem:cyclotomic-local-facts for nondiscrete rational-valued
p-adic valuations, including the valuation on an algebraic closure.
Unlike Module24, no discrete value group or finite number-field
restriction is required. The sign converts the multiplicative value
to additive valuation. The normalization is exactly v_p(p)=1. -/
namespace PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation
open WithZero
open scoped BigOperators
noncomputable section
variable {L : Type*} [Field L]
variable (w : Valuation L ℚᵐ⁰)

theorem root_value_one {u : L} {n : ℕ} (hn : n ≠ 0) (hu : u^n = 1) :
    w u = 1 := by
  have hpow : w u ^ n = 1 := by rw [← map_pow, hu, map_one]
  have hne : w u ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hpow
    exact zero_ne_one hpow
  have hlog := congrArg (WithZero.log : ℚᵐ⁰ → ℚ) hpow
  rw [WithZero.log_pow, WithZero.log_one, nsmul_eq_mul] at hlog
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hl : WithZero.log (w u) = 0 := (mul_eq_zero.mp hlog).resolve_left hn'
  calc
    w u = WithZero.exp (WithZero.log (w u)) := (WithZero.exp_log hne).symm
    _ = 1 := by rw [hl, WithZero.exp_zero]

/-- Powers cannot increase the multiplicative valuation of a root difference. -/
theorem power_difference_le {u : L} (hu : w u = 1) (i : ℕ) :
    w (1-u^i) ≤ w (1-u) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 1-u^(i+1) = (1-u^i)+u^i*(1-u) by rw [pow_succ]; ring]
    apply w.map_add_le ih
    rw [map_mul, map_pow, hu, one_pow, one_mul]

/-- All primitive roots of a given positive order give the same value at 1. -/
theorem primitive_difference_eq {n : ℕ} (hn : 0 < n) {u v : L}
    (hu : IsPrimitiveRoot u n) (hv : IsPrimitiveRoot v n) :
    w (1-u) = w (1-v) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, _, hi⟩ := hu.eq_pow_of_pow_eq_one hv.pow_eq_one
  obtain ⟨j, _, hj⟩ := hv.eq_pow_of_pow_eq_one hu.pow_eq_one
  apply le_antisymm
  · calc
      w (1-u) = w (1-v^j) := by rw [hj]
      _ ≤ w (1-v) := power_difference_le w (root_value_one w hn.ne' hv.pow_eq_one) j
  · calc
      w (1-v) = w (1-u^i) := by rw [hi]
      _ ≤ w (1-u) := power_difference_le w (root_value_one w hn.ne' hu.pow_eq_one) i

/-- The prime-power cyclotomic product at 1 is exactly p. -/
theorem primitive_product_at_one (p s : ℕ) [Fact (Nat.Prime p)] {u : L}
    (hu : IsPrimitiveRoot u (p^(s+1))) :
    (∏ z ∈ primitiveRoots (p^(s+1)) L, (1-z)) = (p : L) := by
  classical
  have h := Polynomial.eval_one_cyclotomic_prime_pow (R := L) (p := p) s
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hu] at h
  simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] using h

/-- Apply the actual valuation to the cyclotomic product. -/
theorem prime_value_as_root_power (p s : ℕ) [Fact (Nat.Prime p)] {u : L}
    (hu : IsPrimitiveRoot u (p^(s+1))) :
    w (p : L) = w (1-u) ^ (p^s*(p-1)) := by
  classical
  have hp := (Fact.out : Nat.Prime p).pos
  have hn : 0 < p^(s+1) := pow_pos hp _
  calc
    w (p : L) = w (∏ z ∈ primitiveRoots (p^(s+1)) L, (1-z)) := by
      rw [primitive_product_at_one p s hu]
    _ = ∏ z ∈ primitiveRoots (p^(s+1)) L, w (1-z) := map_prod w _ _
    _ = ∏ _z ∈ primitiveRoots (p^(s+1)) L, w (1-u) := by
      apply Finset.prod_congr rfl
      intro z hz
      exact primitive_difference_eq w hn ((mem_primitiveRoots hn).mp hz) hu
    _ = w (1-u) ^ (p^s*(p-1)) := by
      rw [Finset.prod_const, hu.card_primitiveRoots,
        Nat.totient_prime_pow_succ (Fact.out : Nat.Prime p)]


theorem root_unity_normalized_value (p s : ℕ) [Fact (Nat.Prime p)] {u : L}
    (hu : IsPrimitiveRoot u (p^(s+1)))
    (hnorm : -WithZero.log (w (p : L)) = 1) :
    -WithZero.log (w (1-u)) = 1 / ((p^s*(p-1) : ℕ) : ℚ) := by
  have hlog := congrArg (WithZero.log : ℚᵐ⁰ → ℚ)
    (prime_value_as_root_power w p s hu)
  rw [WithZero.log_pow, nsmul_eq_mul] at hlog
  have hd : (p^s*(p-1) : ℕ) ≠ 0 := by
    have hp := (Fact.out : Nat.Prime p).two_le
    exact mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
  have hdq : ((p^s*(p-1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hd
  apply (eq_div_iff hdq).2
  calc
    -WithZero.log (w (1-u)) * ((p^s*(p-1) : ℕ) : ℚ) =
        -(((p^s*(p-1) : ℕ) : ℚ) * WithZero.log (w (1-u))) := by ring
    _ = -WithZero.log (w (p : L)) := by rw [← hlog]
    _ = 1 := hnorm

end
end PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation
#print axioms PaperIIClean.Manuscript.CyclotomicLocalFacts.RationalValuation.root_unity_normalized_value
