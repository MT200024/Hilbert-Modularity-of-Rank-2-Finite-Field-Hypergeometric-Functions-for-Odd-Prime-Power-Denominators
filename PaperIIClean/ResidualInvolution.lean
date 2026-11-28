
import Mathlib.Tactic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Polynomial.Basic

/-!
Paper II, authoritative manuscript uploaded 2026-11-24.
Labels: prop:direct-residual, eq:direct-residual, rem:descent-choice,
lem:ratio-field, thm:input-CBN.

Algebra of the residual characteristic polynomial, normal fixed vectors,
and the two-dimensional action of an involution of determinant -1.
The quotient action and its determinant are hypotheses, not new axioms.
No Galois representation or semisimplification is constructed in this file.
-/

namespace PaperIIClean.Module8

section Polynomial

variable {k : Type*} [Field k]

/-- The residual trace 2 and determinant 1 give the polynomial (X-1)^2. -/
theorem residual_polynomial (tr det : k) (ht : tr = 2) (hd : det = 1) :
    (Polynomial.X : Polynomial k)^2 - Polynomial.C tr * Polynomial.X +
      Polynomial.C det = (Polynomial.X - 1)^2 := by
  rw [ht, hd]
  have htwo : Polynomial.C (2 : k) = (2 : Polynomial k) := by
    exact map_natCast (Polynomial.C : k →+* Polynomial k) 2
  rw [htwo, map_one]
  ring

end Polynomial

section FixedVectors

variable {G V : Type*} [Group G] [MulAction G V]

/-- Normality makes the set of H-fixed vectors invariant under G. -/
theorem normal_fixed_preserved (H : Subgroup G)
    (hconj : ∀ g h : G, h ∈ H → g⁻¹ * h * g ∈ H)
    (v : V) (hv : ∀ h : G, h ∈ H → h • v = v) (g : G) :
    ∀ h : G, h ∈ H → h • (g • v) = g • v := by
  intro h hh
  have he : h * g = g * (g⁻¹ * h * g) := by group
  rw [← mul_smul, he, mul_smul, hv _ (hconj g h hh)]

end FixedVectors

section Involution

variable {k : Type*} [Field k]

/-- Action of the matrix with rows (a,b) and (c,d) on a column vector. -/
def action (a b c d : k) (v : k × k) : k × k :=
  (a * v.1 + b * v.2, c * v.1 + d * v.2)

/-- Determinant of the matrix with columns v and w. -/
def columnDet (v w : k × k) : k :=
  v.1 * w.2 - v.2 * w.1

/-- The action squares to the identity under the four entry equations. -/
theorem action_sq (a b c d : k)
    (h11 : a*a + b*c = 1) (h12 : a*b + b*d = 0)
    (h21 : c*a + d*c = 0) (h22 : c*b + d*d = 1)
    (v : k × k) : action a b c d (action a b c d v) = v := by
  apply Prod.ext
  · change a*(a*v.1+b*v.2)+b*(c*v.1+d*v.2) = v.1
    linear_combination v.1 * h11 + v.2 * h12
  · change c*(a*v.1+b*v.2)+d*(c*v.1+d*v.2) = v.2
    linear_combination v.1 * h21 + v.2 * h22

/-- A two-dimensional involution of determinant -1 has trace zero. -/
theorem involution_trace_zero (a b c d : k)
    (h11 : a*a+b*c = 1) (h22 : c*b+d*d = 1)
    (hdet : a*d-b*c = -1) : a+d = 0 := by
  have ha : a*(a+d) = 0 := by
    linear_combination h11 + hdet
  have hd : d*(a+d) = 0 := by
    linear_combination h22 + hdet
  by_contra hn
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right hn
  have hd0 : d = 0 := (mul_eq_zero.mp hd).resolve_right hn
  exact hn (by rw [ha0, hd0, zero_add])

/-- The involution has opposite eigenvalues: its quadratic polynomial splits. -/
theorem involution_polynomial (a b c d : k)
    (h11 : a*a+b*c = 1) (h22 : c*b+d*d = 1)
    (hdet : a*d-b*c = -1) :
    (Polynomial.X : Polynomial k)^2 - Polynomial.C (a+d) * Polynomial.X +
      Polynomial.C (a*d-b*c) =
        (Polynomial.X - 1)*(Polynomial.X + 1) := by
  rw [involution_trace_zero a b c d h11 h22 hdet,
    hdet, map_zero, zero_mul, sub_zero, map_neg, map_one]
  ring

/-- Explicit eigenvectors in the chart b nonzero. -/
theorem eigenvectors_b (a b c : k) (h : a*a+b*c = 1) :
    action a b c (-a) (b, 1-a) = (b, 1-a) ∧
    action a b c (-a) (b, -1-a) = (-b, -(-1-a)) ∧
    columnDet (b, 1-a) (b, -1-a) = -(2*b) := by
  constructor
  · apply Prod.ext
    · change a*b+b*(1-a) = b
      ring
    · change c*b+(-a)*(1-a) = 1-a
      linear_combination h
  constructor
  · apply Prod.ext
    · change a*b+b*(-1-a) = -b
      ring
    · change c*b+(-a)*(-1-a) = -(-1-a)
      linear_combination h
  · change b*(-1-a)-(1-a)*b = -(2*b)
    ring

/-- Explicit eigenvectors in the chart c nonzero. -/
theorem eigenvectors_c (a c : k) (h : a*a = 1) :
    action a 0 c (-a) (1+a, c) = (1+a, c) ∧
    action a 0 c (-a) (a-1, c) = (-(a-1), -c) ∧
    columnDet (1+a, c) (a-1, c) = 2*c := by
  constructor
  · apply Prod.ext
    · change a*(1+a)+0*c = 1+a
      linear_combination h
    · change c*(1+a)+(-a)*c = c
      ring
  constructor
  · apply Prod.ext
    · change a*(a-1)+0*c = -(a-1)
      linear_combination h
    · change c*(a-1)+(-a)*c = -c
      ring
  · change (1+a)*c-c*(a-1) = 2*c
    ring

/-- Two independent eigenvectors, with respective eigenvalues +1 and -1.
The nonzero column determinant is the independence criterion in dimension two. -/
theorem involution_eigenbasis_coordinates (a b c d : k)
    (h2 : (2 : k) ≠ 0)
    (h11 : a*a+b*c = 1) (h22 : c*b+d*d = 1)
    (hdet : a*d-b*c = -1) :
    ∃ v w : k × k, action a b c d v = v ∧
      action a b c d w = (-w.1, -w.2) ∧
      columnDet v w ≠ 0 := by
  have ht := involution_trace_zero a b c d h11 h22 hdet
  have hd : d = -a := by linear_combination ht
  subst d
  by_cases hb : b = 0
  · subst b
    have ha : a*a = 1 := by simpa using h11
    by_cases hc : c = 0
    · subst c
      have hprod : (a-1)*(a+1) = 0 := by
        linear_combination ha
      rcases mul_eq_zero.mp hprod with hp | hm
      · have h : a = 1 := sub_eq_zero.mp hp
        subst a
        refine ⟨(1, 0), (0, 1), ?_, ?_, ?_⟩
        · norm_num [action]
        · norm_num [action]
        · norm_num [columnDet]
      · have h : a = -1 := by linear_combination hm
        subst a
        refine ⟨(0, 1), (1, 0), ?_, ?_, ?_⟩
        · norm_num [action]
        · norm_num [action]
        · norm_num [columnDet]
    · obtain ⟨hv, hw, hd'⟩ := eigenvectors_c a c ha
      exact ⟨(1+a, c), (a-1, c), hv, hw, by
        rw [hd']
        exact mul_ne_zero h2 hc⟩
  · obtain ⟨hv, hw, hd'⟩ := eigenvectors_b a b c h11
    exact ⟨(b, 1-a), (b, -1-a), hv, hw, by
      rw [hd']
      exact neg_ne_zero.mpr (mul_ne_zero h2 hb)⟩

/-- A nonzero column determinant gives an explicit spanning identity. -/
theorem eigenbasis_spans (v w z : k × k)
    (h : columnDet v w ≠ 0) :
    ∃ r s : k, (r*v.1+s*w.1, r*v.2+s*w.2) = z := by
  have hn : v.1*w.2-v.2*w.1 ≠ 0 := h
  let r := (z.1*w.2-z.2*w.1) / (v.1*w.2-v.2*w.1)
  let s := (v.1*z.2-v.2*z.1) / (v.1*w.2-v.2*w.1)
  refine ⟨r, s, ?_⟩
  apply Prod.ext
  · change r*v.1+s*w.1 = z.1
    calc
      r*v.1+s*w.1 =
          (z.1 * (v.1*w.2-v.2*w.1)) /
            (v.1*w.2-v.2*w.1) := by
        simp only [r, s, div_eq_mul_inv]
        ring
      _ = z.1 := (div_eq_iff hn).2 rfl
  · change r*v.2+s*w.2 = z.2
    calc
      r*v.2+s*w.2 =
          (z.2 * (v.1*w.2-v.2*w.1)) /
            (v.1*w.2-v.2*w.1) := by
        simp only [r, s, div_eq_mul_inv]
        ring
      _ = z.2 := (div_eq_iff hn).2 rfl

/-- Twisting the pair (1,delta) by a quadratic character exchanges it. -/
theorem quadratic_twist_swap (delta : k) (h : delta*delta = 1) :
    (delta*1, delta*delta) = (delta, 1) := by
  rw [mul_one, h]

/-- A quadratic character value equals its own inverse. -/
theorem quadratic_self_inverse (delta : k)
    (h : delta*delta = 1) : delta⁻¹ = delta := by
  have hn : delta ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel₀ hn, h]

end Involution

end PaperIIClean.Module8

#print axioms PaperIIClean.Module8.residual_polynomial
#print axioms PaperIIClean.Module8.normal_fixed_preserved
#print axioms PaperIIClean.Module8.action_sq
#print axioms PaperIIClean.Module8.involution_trace_zero
#print axioms PaperIIClean.Module8.involution_polynomial
#print axioms PaperIIClean.Module8.eigenvectors_b
#print axioms PaperIIClean.Module8.eigenvectors_c
#print axioms PaperIIClean.Module8.involution_eigenbasis_coordinates
#print axioms PaperIIClean.Module8.eigenbasis_spans
#print axioms PaperIIClean.Module8.quadratic_twist_swap
#print axioms PaperIIClean.Module8.quadratic_self_inverse
