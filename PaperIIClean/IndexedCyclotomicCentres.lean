import PaperIIClean.CyclotomicRootValuations
import Mathlib.Tactic

/-!
Paper II: lem:center-bounds, eq:center-distance, lem:ternary-centers.
The indices are positive and satisfy 2*j < N, equivalent to the
manuscript's half-range for odd N. Normalized orders are used only
on nonzero elements in the centre formulas.
-/
namespace PaperIIClean.Module25
open WithZero
noncomputable section

section Indices
variable {K : Type*} [Field K]

/-- The positive centre, with the manuscript's indexing. -/
def centrePlus (z : K) (j : ℕ) : K := z^j + (z^j)⁻¹

/-- The negative centre. -/
def centreMinus (z : K) (j : ℕ) : K := -centrePlus z j

/-- Every power of a primitive N-th root is an N-th root. -/
theorem indexed_root_power {z : K} {N : ℕ} (hz : IsPrimitiveRoot z N) (j : ℕ) :
    (z^j)^N = 1 := by
  rw [← pow_mul, Nat.mul_comm j N, pow_mul, hz.pow_eq_one, one_pow]

/-- The half-range excludes the trivial root. -/
theorem indexed_root_ne_one {z : K} {N j : ℕ} (hz : IsPrimitiveRoot z N)
    (hj : 0 < j) (hhalf : 2*j < N) : z^j ≠ 1 :=
  hz.pow_ne_one_of_pos_of_lt hj.ne' (by omega)

/-- Distinct indices in the half-range give distinct roots. -/
theorem indexed_roots_distinct {z : K} {N j k : ℕ} (hz : IsPrimitiveRoot z N)
    (hj : 2*j < N) (hk : 2*k < N) (hjk : j ≠ k) : z^j ≠ z^k := by
  intro h
  exact hjk (hz.pow_inj (by omega) (by omega) h)

/-- Distinct positive half-range indices cannot give inverse roots. -/
theorem indexed_roots_not_inverse {z : K} {N j k : ℕ} (hz : IsPrimitiveRoot z N)
    (hj : 0 < j) (hj' : 2*j < N) (hk' : 2*k < N) : z^j*z^k ≠ 1 := by
  rw [← pow_add]
  exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)

/-- The positive centres are distinct in the half-range. -/
theorem indexed_centres_distinct {z : K} {N j k : ℕ} (hz : IsPrimitiveRoot z N)
    (hj : 0 < j) (hj' : 2*j < N) (hk' : 2*k < N) (hjk : j ≠ k) :
    centrePlus z j ≠ centrePlus z k := by
  have hz0 := hz.ne_zero (show N ≠ 0 by omega)
  intro h
  have hf := Module9.centre_distance_factor (z^j) (z^k)
    (pow_ne_zero _ hz0) (pow_ne_zero _ hz0)
  have he : (z^j-z^k)*(1-(z^j)⁻¹*(z^k)⁻¹) = 0 := by
    rw [← hf]
    exact sub_eq_zero.mpr h
  rcases mul_eq_zero.mp he with hd | hi
  · exact indexed_roots_distinct hz hj' hk' hjk (sub_eq_zero.mp hd)
  · have hprod : z^j*z^k*((z^j)⁻¹*(z^k)⁻¹) = 1 := by
      calc
        _ = (z^j*(z^j)⁻¹)*(z^k*(z^k)⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ (pow_ne_zero _ hz0),
          mul_inv_cancel₀ (pow_ne_zero _ hz0), one_mul]
    have hi' : (z^j)⁻¹*(z^k)⁻¹ = 1 := (sub_eq_zero.mp hi).symm
    rw [hi', mul_one] at hprod
    exact indexed_roots_not_inverse hz hj hj' hk' hprod
end Indices

/-- The rational normalization of an actual multiplicative valuation. -/
def vnorm {K : Type*} [Field K] (w : Valuation K ℤᵐ⁰) (p : ℕ) (x : K) : ℚ :=
  Module23.normalizedOrder (w (p : K)) (w x)

section Values
variable {K : Type*} [Field K]
variable (w : Valuation K ℤᵐ⁰) (p : ℕ)

/-- Inversion preserves the difference valuation for a nontrivial root. -/
theorem indexed_inverse_difference {u : K} {n : ℕ} (hn : n ≠ 0)
    (hu : u^n = 1) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    vnorm w p (1-u⁻¹) = vnorm w p (1-u) := by
  apply Module9.inverse_difference_value (vnorm w p) (Module24.normalized_mul w p) u hu0 hu1
  apply Module24.normalized_unit w p
  rw [w.map_neg, Module24.inverse_unit_value w hu0 (Module24.root_value_one w hn hu)]

/-- Exact offsets for both signs of an indexed centre. -/
theorem indexed_offsets_exact {z : K} {N j : ℕ} (hz : IsPrimitiveRoot z N)
    (hj : 0 < j) (hj' : 2*j < N) :
    vnorm w p (centreMinus z j+2) = 2*vnorm w p (1-z^j) ∧
    vnorm w p (centrePlus z j-2) = 2*vnorm w p (1-z^j) := by
  have hN : N ≠ 0 := by omega
  have h := Module24.centre_offset_exact w p hN (indexed_root_power hz j)
    (pow_ne_zero j (hz.ne_zero hN)) (indexed_root_ne_one hz hj hj')
  constructor
  · rw [show centreMinus z j+2 = 2-z^j-(z^j)⁻¹ by unfold centreMinus centrePlus; ring]
    exact h
  · rw [show centrePlus z j-2 = -(2-z^j-(z^j)⁻¹) by unfold centrePlus; ring]
    rw [show vnorm w p (-(2-z^j-(z^j)⁻¹)) = vnorm w p (2-z^j-(z^j)⁻¹) from
      Module24.normalized_neg w p _]
    exact h

/-- Exact distance formula for increasing indices, using positive exponents. -/
theorem indexed_distance_exact {z : K} {N j k : ℕ} (hz : IsPrimitiveRoot z N)
    (hj : 0 < j) (hjk : j < k) (hk : 2*k < N) :
    vnorm w p (centrePlus z k-centrePlus z j) =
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
  have he := Module24.centre_distance_exact w p hN (indexed_root_power hz j) hk0 hj0 hr hs
  change vnorm w p ((z^k+(z^k)⁻¹)-(z^j+(z^j)⁻¹)) =
    vnorm w p (1-z^k/z^j)+vnorm w p (1-(z^k)⁻¹*(z^j)⁻¹) at he
  rw [he, hratio, hinv, indexed_inverse_difference w p hN (indexed_root_power hz (j+k))
    (pow_ne_zero _ hz0) (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega))]

/-- The two signed centre distances agree. -/
theorem signed_distance_eq (z : K) (j k : ℕ) :
    vnorm w p (centreMinus z k-centreMinus z j) = vnorm w p (centrePlus z k-centrePlus z j) := by
  rw [show centreMinus z k-centreMinus z j = -(centrePlus z k-centrePlus z j) by unfold centreMinus; ring]
  exact Module24.normalized_neg w p _

/-- The positive offset bound of lem:center-bounds, for the actual indices. -/
theorem indexed_offset_bound (a : ℕ) [Fact (Nat.Prime p)] {z : K} {j : ℕ}
    (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j) (hj' : 2*j < p^a)
    (hpval : WithZero.log (w (p : K)) ≠ 0) :
    0 < vnorm w p (centreMinus z j+2) ∧ vnorm w p (centreMinus z j+2) ≤ 2/((p : ℚ)-1) := by
  rw [(indexed_offsets_exact w p hz hj hj').1]
  obtain ⟨hpos, hle⟩ := Module24.power_root_bounds w p a (indexed_root_power hz j)
    (indexed_root_ne_one hz hj hj') hpval
  exact Module9.centre_offset_bound (p : ℚ) _ hpos hle

/-- The general centre-distance bound, with the half-range conditions proved sufficient. -/
theorem indexed_distance_bound (a : ℕ) [Fact (Nat.Prime p)] {z : K} {j k : ℕ}
    (hz : IsPrimitiveRoot z (p^a)) (hj : 0 < j) (hjk : j < k) (hk : 2*k < p^a)
    (hpval : WithZero.log (w (p : K)) ≠ 0) :
    vnorm w p (centrePlus z k-centrePlus z j) ≤ 2/((p : ℚ)-1) := by
  rw [indexed_distance_exact w p hz hj hjk hk]
  exact Module9.centre_distance_bound (p : ℚ) _ _
    (Module24.power_root_bounds w p a (indexed_root_power hz (k-j))
      (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)) hpval).2
    (Module24.power_root_bounds w p a (indexed_root_power hz (j+k))
      (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)) hpval).2
end Values

section Ternary

/-- Divisibility by 3^(b+1) after multiplying by 3 detects 3^b. -/
theorem ternary_cube_divisibility (b d : ℕ) : 3^(b+1) ∣ 3*d ↔ 3^b ∣ d := by
  rw [pow_succ']
  constructor
  · exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
  · exact Nat.mul_dvd_mul_left 3

/-- There is only one positive multiple of m in the open half-range of 3m. -/
theorem unique_half_multiple (m j : ℕ) (_hm : 0 < m) (hj : 0 < j)
    (hh : 2*j < 3*m) (hd : m ∣ j) : j = m := by
  obtain ⟨t, ht⟩ := hd
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht; omega
  have ht2 : t < 2 := by
    by_contra h
    have hle := Nat.mul_le_mul_left m (show 2 ≤ t by omega)
    omega
  have ht1 : t = 1 := by omega
  simpa [ht1] using ht

/-- Both difference and sum cannot have order dividing three. -/
theorem ternary_exponents_separated (b j k : ℕ) (hj : 0 < j) (hjk : j < k)
    (hk : 2*k < 3^(b+1)) : ¬ (3^b ∣ k-j ∧ 3^b ∣ j+k) := by
  intro h
  have hm : 0 < (3 : ℕ)^b := pow_pos (by decide) _
  have hh : 2*k < 3*3^b := by simpa only [pow_succ'] using hk
  have hd1 : k-j = 3^b := unique_half_multiple (3^b) (k-j) hm (by omega) (by omega) h.1
  obtain ⟨t, ht⟩ := h.2
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with h0 | h1
    · simp [h0] at ht; omega
    · simp [h1] at ht; omega
  have ht3 : t < 3 := by
    by_contra hlt
    have hle := Nat.mul_le_mul_left (3^b) (show 3 ≤ t by omega)
    omega
  have ht' : t = 2 := by omega
  rw [ht'] at ht
  have hodd : Odd ((3 : ℕ)^b) := (by decide : Odd (3 : ℕ)).pow
  obtain ⟨r, hr⟩ := hodd
  omega

variable {K : Type*} [Field K]
variable (w : Valuation K ℤᵐ⁰)

/-- The unique order-three index in the manuscript's half-range. -/
theorem ternary_order_three_index (b : ℕ) {z : K} {j : ℕ}
    (hz : IsPrimitiveRoot z (3^(b+1))) (hj : 0 < j) (hh : 2*j < 3^(b+1)) :
    (z^j)^3 = 1 ↔ j = 3^b := by
  rw [← pow_mul, mul_comm j 3, hz.pow_eq_one_iff_dvd, ternary_cube_divisibility]
  constructor
  · exact unique_half_multiple (3^b) j (pow_pos (by decide) _) hj (by simpa only [pow_succ'] using hh)
  · intro h; subst j; exact dvd_rfl

/-- A nontrivial 3-power root not of order three has normalized value at most 1/6. -/
theorem ternary_large_order_bound (a : ℕ) {u : K} (hu : u^(3^a) = 1)
    (hu1 : u ≠ 1) (hu3 : u^3 ≠ 1) (hpval : WithZero.log (w (3 : K)) ≠ 0) :
    vnorm w 3 (1-u) ≤ 1/6 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨s, hs⟩ := Module24.primitive_prime_power_of_pow 3 a hu hu1
  cases s with
  | zero => exact (hu3 (by simpa using hs.pow_eq_one)).elim
  | succ s =>
    change Module23.normalizedOrder (w (3 : K)) (w (1-u)) ≤ 1/6
    have hv := Module24.normalized_root_any_field w 3 (s+1) hs hpval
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
    vnorm w 3 (centrePlus z k-centrePlus z j) ≤ 2/3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu := indexed_root_power hz (k-j)
  have ht := indexed_root_power hz (j+k)
  have hu1 := hz.pow_ne_one_of_pos_of_lt (show k-j ≠ 0 by omega) (show k-j < 3^(b+1) by omega)
  have ht1 := hz.pow_ne_one_of_pos_of_lt (show j+k ≠ 0 by omega) (show j+k < 3^(b+1) by omega)
  have hnot : ¬ ((z^(k-j))^3 = 1 ∧ (z^(j+k))^3 = 1) := by
    intro h
    apply ternary_exponents_separated b j k hj hjk hk
    constructor
    · apply (ternary_cube_divisibility b (k-j)).1
      apply (hz.pow_eq_one_iff_dvd _).1
      rw [mul_comm 3 (k-j), pow_mul]
      exact h.1
    · apply (ternary_cube_divisibility b (j+k)).1
      apply (hz.pow_eq_one_iff_dvd _).1
      rw [mul_comm 3 (j+k), pow_mul]
      exact h.2
  have h1 := (Module24.power_root_bounds w 3 (b+1) hu hu1 hpval).2
  have h2 := (Module24.power_root_bounds w 3 (b+1) ht ht1 hpval).2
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
    vnorm w 3 (centreMinus z j+2) = 1 ↔ j = 3^b := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu1 := indexed_root_ne_one hz hj hh
  rw [(indexed_offsets_exact w 3 hz hj hh).1]
  constructor
  · intro h
    apply (ternary_order_three_index b hz hj hh).1
    by_contra hc
    have hb := ternary_large_order_bound w (b+1) (indexed_root_power hz j) hu1 hc hpval
    linarith
  · intro h
    have hc := (ternary_order_three_index b hz hj hh).2 h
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
    change 2*Module23.normalizedOrder (w (3 : K)) (w (1-z^j)) = 1
    have hv := Module24.normalized_root_any_field w 3 0 hp' hpval
    rw [show ((3 : ℕ) : K) = (3 : K) by norm_num] at hv
    rw [hv]
    norm_num

end Ternary
end
end PaperIIClean.Module25

#print axioms PaperIIClean.Module25.centrePlus
#print axioms PaperIIClean.Module25.centreMinus
#print axioms PaperIIClean.Module25.indexed_root_power
#print axioms PaperIIClean.Module25.indexed_root_ne_one
#print axioms PaperIIClean.Module25.indexed_roots_distinct
#print axioms PaperIIClean.Module25.indexed_roots_not_inverse
#print axioms PaperIIClean.Module25.indexed_centres_distinct
#print axioms PaperIIClean.Module25.vnorm
#print axioms PaperIIClean.Module25.indexed_inverse_difference
#print axioms PaperIIClean.Module25.indexed_offsets_exact
#print axioms PaperIIClean.Module25.indexed_distance_exact
#print axioms PaperIIClean.Module25.signed_distance_eq
#print axioms PaperIIClean.Module25.indexed_offset_bound
#print axioms PaperIIClean.Module25.indexed_distance_bound
#print axioms PaperIIClean.Module25.ternary_cube_divisibility
#print axioms PaperIIClean.Module25.unique_half_multiple
#print axioms PaperIIClean.Module25.ternary_exponents_separated
#print axioms PaperIIClean.Module25.ternary_order_three_index
#print axioms PaperIIClean.Module25.ternary_large_order_bound
#print axioms PaperIIClean.Module25.ternary_indexed_distance_bound
#print axioms PaperIIClean.Module25.ternary_offset_eq_one
