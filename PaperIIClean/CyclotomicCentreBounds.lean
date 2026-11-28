import Mathlib.Tactic

/-!
Paper II, authoritative manuscript uploaded 2026-11-24.
Labels: lem:center-bounds, eq:center-distance, lem:quadratic-coeff,
prop:twin-splitting-zero, lem:ternary-centers, prop:ternary-twins.

Field identities and rational inequalities for the cyclotomic centres.
The function nu is an abstract rational-valued function on a field; its
multiplicativity on nonzero inputs (in additive notation), unit values,
and local cyclotomic valuation inputs are explicit hypotheses.
No construction of a p-adic valuation or Hensel lifting is asserted.
-/

namespace PaperIIClean.Module9

section FieldIdentities

variable {K : Type*} [Field K]

/-- Product identity for the offset of the negative centre from -2. -/
theorem centre_offset_factor (u : K) (hu : u ≠ 0) :
    2-u-u⁻¹ = (1-u)*(1-u⁻¹) := by
  have h := mul_inv_cancel₀ hu
  linear_combination -h

/-- Inversion changes a root-of-unity difference by a unit factor. -/
theorem inverse_difference_factor (u : K) (hu : u ≠ 0) :
    1-u⁻¹ = -u⁻¹*(1-u) := by
  have h := mul_inv_cancel₀ hu
  linear_combination -h

/-- Product identity for the difference of two symmetric centres. -/
theorem centre_distance_factor (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    (u+u⁻¹)-(v+v⁻¹) = (u-v)*(1-u⁻¹*v⁻¹) := by
  have hU := mul_inv_cancel₀ hu
  have hV := mul_inv_cancel₀ hv
  linear_combination v⁻¹ * hU - u⁻¹ * hV

/-- The denominator in the second derivative computation. -/
theorem centre_square_factor (u : K) (hu : u ≠ 0) :
    (u+u⁻¹)^2-4 = (u-u⁻¹)^2 := by
  have h := mul_inv_cancel₀ hu
  linear_combination 4*h

/-- Each rescaled linear factor has the form used in the cusp proof. -/
theorem rescaled_linear_factor (c d beta x : K) (h : c-d ≠ 0) :
    (c+beta*x-d)/(c-d) = 1+beta*x/(c-d) := by
  rw [show c+beta*x-d = (c-d)+beta*x by ring, add_div, div_self h]

end FieldIdentities

section ValuationIdentities

variable {K : Type*} [Field K]

/-- Inverse root-of-unity differences have equal valuations, given unit value. -/
theorem inverse_difference_value (nu : K → ℚ)
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → nu (x*y) = nu x+nu y)
    (u : K) (hu : u ≠ 0) (hu1 : u ≠ 1)
    (hunit : nu (-u⁻¹) = 0) :
    nu (1-u⁻¹) = nu (1-u) := by
  have h1 : 1-u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have hi : -u⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hu)
  rw [inverse_difference_factor u hu, hmul _ _ hi h1, hunit, zero_add]

/-- The offset valuation is twice the root-of-unity difference valuation. -/
theorem centre_offset_value (nu : K → ℚ)
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → nu (x*y) = nu x+nu y)
    (u : K) (hu : u ≠ 0) (hu1 : u ≠ 1)
    (hunit : nu (-u⁻¹) = 0) :
    nu (2-u-u⁻¹) = 2*nu (1-u) := by
  have h1 : 1-u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have hi : 1-u⁻¹ ≠ 0 := by
    rw [inverse_difference_factor u hu]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hu)) h1
  rw [centre_offset_factor u hu, hmul _ _ h1 hi,
    inverse_difference_value nu hmul u hu hu1 hunit]
  ring

/-- The two signs of the centre have equal offset valuations. -/
theorem signed_centre_offset_value (nu : K → ℚ)
    (hneg : ∀ x : K, nu (-x) = nu x) (u : K) :
    nu (-(u+u⁻¹)+2) = nu ((u+u⁻¹)-2) := by
  rw [show -(u+u⁻¹)+2 = -((u+u⁻¹)-2) by ring, hneg]

/-- Centre distance, using r=u/v and s=(uv)^(-1). -/
theorem centre_distance_value (nu : K → ℚ)
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → nu (x*y) = nu x+nu y)
    (u v r s : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : r ≠ 1) (hs : s ≠ 1)
    (hrel : u = v*r) (hsrel : u⁻¹*v⁻¹ = s)
    (hunit : nu (-v) = 0) :
    nu ((u+u⁻¹)-(v+v⁻¹)) = nu (1-r)+nu (1-s) := by
  have h1 : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have h2 : 1-s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
  have hfirst : u-v = -v*(1-r) := by
    rw [hrel]
    ring
  rw [centre_distance_factor u v hu hv, hfirst, hsrel,
    hmul _ _ (mul_ne_zero hnv h1) h2, hmul _ _ hnv h1, hunit, zero_add]

/-- Extract the coefficient valuation from the product identity.
The derivative identity and the valuation of its right side are inputs. -/
theorem quadratic_coefficient_value (nu : K → ℚ)
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → nu (x*y) = nu x+nu y)
    (H c : K) (a e : ℚ) (hH : H ≠ 0) (hc : c^2-4 ≠ 0)
    (hcent : nu (c^2-4) = e) (hprod : nu (H*(c^2-4)) = 2*a) :
    nu H = 2*a-e := by
  rw [hmul _ _ hH hc, hcent] at hprod
  linarith

end ValuationIdentities

section RationalBounds

/-- An auxiliary bound on a nonnegative integral power. -/
theorem power_ge_one (p : ℚ) (hp : 1 ≤ p) (b : ℕ) : 1 ≤ p^b := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [pow_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr ih) (sub_nonneg.mpr hp)]

/-- Bound the numerical formula for a cyclotomic root-of-unity valuation. -/
theorem root_unity_value_bound (p : ℚ) (hp : 1 < p) (b : ℕ) :
    0 < 1/(p^b*(p-1)) ∧ 1/(p^b*(p-1)) ≤ 1/(p-1) := by
  have hp1 : 0 < p-1 := by linarith
  have hb := power_ge_one p (le_of_lt hp) b
  have hd : 0 < p^b*(p-1) := mul_pos (by linarith) hp1
  constructor
  · exact div_pos (by norm_num) hd
  · apply div_le_div_of_nonneg_left (by norm_num) hp1
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (le_of_lt hp1)

/-- Doubling the individual bound gives b_p. -/
theorem centre_offset_bound (p t : ℚ)
    (ht : 0 < t) (hb : t ≤ 1/(p-1)) :
    0 < 2*t ∧ 2*t ≤ 2/(p-1) := by
  constructor
  · linarith
  · calc
      2*t ≤ 2*(1/(p-1)) := by linarith
      _ = 2/(p-1) := by ring

/-- Adding two individual bounds gives the centre-distance bound. -/
theorem centre_distance_bound (p t s : ℚ)
    (ht : t ≤ 1/(p-1)) (hs : s ≤ 1/(p-1)) :
    t+s ≤ 2/(p-1) := by
  calc
    t+s ≤ 2*(1/(p-1)) := by linarith
    _ = 2/(p-1) := by ring

/-- The sharper ternary bound once one order is at least nine. -/
theorem ternary_distance_bound (t s : ℚ)
    (h : (t ≤ 1/6 ∧ s ≤ 1/2) ∨ (s ≤ 1/6 ∧ t ≤ 1/2)) :
    t+s ≤ 2/3 := by
  rcases h with h | h
  · linarith [h.1, h.2]
  · linarith [h.1, h.2]

/-- The depth obtained by taking the valuation of the rescaling square. -/
theorem twin_depth_formula (a k e s : ℚ) (h : 2*s = k-(2*a-e)) :
    s = (k-2*a+e)/2 := by linarith

/-- Strict separation at the stated sufficient depth for p >= 5. -/
theorem deep_cusp_bound (p a k e : ℚ) (hp : 5 ≤ p)
    (hk : 2*a+1 ≤ k) (he : 0 < e) :
    2/(p-1) < (k-2*a+e)/2 ∧ 2/(p-1) < k-2*a := by
  have hpos : 0 < p-1 := by linarith
  have hb : 2/(p-1) ≤ 1/2 := by
    apply (div_le_iff₀ hpos).2
    linarith
  constructor <;> linarith

/-- Strict separation at the stated sufficient ternary depth. -/
theorem ternary_deep_cusp_bound (a k e : ℚ)
    (hk : 2*a+2 ≤ k) (he : 0 < e) :
    1 < (k-2*a+e)/2 ∧ 2 ≤ k-2*a := by
  constructor <;> linarith

/-- At the shallower ternary depth the order-three centre is on the boundary. -/
theorem ternary_boundary (a : ℚ) :
    ((2*a+1)-2*a+1)/2 = 1 := by ring

end RationalBounds

end PaperIIClean.Module9

#print axioms PaperIIClean.Module9.centre_offset_factor
#print axioms PaperIIClean.Module9.inverse_difference_factor
#print axioms PaperIIClean.Module9.centre_distance_factor
#print axioms PaperIIClean.Module9.centre_square_factor
#print axioms PaperIIClean.Module9.rescaled_linear_factor
#print axioms PaperIIClean.Module9.inverse_difference_value
#print axioms PaperIIClean.Module9.centre_offset_value
#print axioms PaperIIClean.Module9.signed_centre_offset_value
#print axioms PaperIIClean.Module9.centre_distance_value
#print axioms PaperIIClean.Module9.quadratic_coefficient_value
#print axioms PaperIIClean.Module9.power_ge_one
#print axioms PaperIIClean.Module9.root_unity_value_bound
#print axioms PaperIIClean.Module9.centre_offset_bound
#print axioms PaperIIClean.Module9.centre_distance_bound
#print axioms PaperIIClean.Module9.ternary_distance_bound
#print axioms PaperIIClean.Module9.twin_depth_formula
#print axioms PaperIIClean.Module9.deep_cusp_bound
#print axioms PaperIIClean.Module9.ternary_deep_cusp_bound
#print axioms PaperIIClean.Module9.ternary_boundary
