
import Mathlib.Tactic

/-!
Paper II, authoritative manuscript uploaded 2026-11-24.
Labels: prop:twin-splitting-zero, thm:deep-toric, prop:ternary-twins.

Rescaled cusp equations, reduction of the normalized factors, and
valuation identities for lifted roots. The existence and uniqueness
of the lifts and the local valuation hypotheses are not asserted here.
-/

namespace PaperIIClean.Module10

section Rescaling

variable {K : Type*} [Field K]

/-- Normalization of a factor of the form Z-d. -/
theorem linear_ratio (c d b x : K) (h : c-d ≠ 0) :
    (c+b*x-d)/(c-d) = 1+(b/(c-d))*x := by
  apply (div_eq_iff h).2
  have hc : (b/(c-d))*(c-d) = b :=
    div_mul_cancel₀ b h
  calc
    c+b*x-d = (c-d)+b*x := by ring
    _ = (c-d)+((b/(c-d))*(c-d))*x := by rw [hc]
    _ = (1+(b/(c-d))*x)*(c-d) := by ring

/-- Rescaling at a double centre at cusp zero. -/
theorem twin_rescale_zero (P H : K → K) (c b d x : K)
    (hP : ∀ z, P z = (z-c)^2 * H z)
    (hb : b^2 * H c = d) (hd : d ≠ 0) (hH : H c ≠ 0) :
    (P (c+b*x)-d)/d = x^2*(H (c+b*x)/H c)-1 := by
  have hc : (H (c+b*x)/H c)*H c = H (c+b*x) :=
    div_mul_cancel₀ (H (c+b*x)) hH
  apply (div_eq_iff hd).2
  calc
    P (c+b*x)-d = b^2*x^2*H (c+b*x)-d := by
      rw [hP]
      ring
    _ = b^2*x^2*((H (c+b*x)/H c)*H c)-d := by rw [hc]
    _ = (x^2*(H (c+b*x)/H c)-1)*d := by
      rw [← hb]
      ring

/-- Rescaling at a double centre at cusp one. -/
theorem twin_rescale_one (P H : K → K) (c b d x : K)
    (hP : ∀ z, P z = (z-c)^2 * H z)
    (hb : b^2 * H c = -d) (hd : d ≠ 0) (hH : H c ≠ 0) :
    (P (c+b*x)+d)/d = 1-x^2*(H (c+b*x)/H c) := by
  have hc : (H (c+b*x)/H c)*H c = H (c+b*x) :=
    div_mul_cancel₀ (H (c+b*x)) hH
  have he : d = -(b^2 * H c) := by linear_combination hb
  apply (div_eq_iff hd).2
  calc
    P (c+b*x)+d = b^2*x^2*H (c+b*x)+d := by
      rw [hP]
      ring
    _ = b^2*x^2*((H (c+b*x)/H c)*H c)+d := by rw [hc]
    _ = (1-x^2*(H (c+b*x)/H c))*d := by
      rw [he]
      ring

/-- Rescaling the exceptional simple centre. -/
theorem simple_rescale (P G : K → K) (c g d x : K)
    (hP : ∀ z, P z = (z-c)*(G z)^2)
    (hg : g*(G c)^2 = d) (hd : d ≠ 0) (hG : G c ≠ 0) :
    (P (c+g*x)-d)/d = x*(G (c+g*x)/G c)^2-1 := by
  have hc : (G (c+g*x)/G c)*G c = G (c+g*x) :=
    div_mul_cancel₀ (G (c+g*x)) hG
  apply (div_eq_iff hd).2
  calc
    P (c+g*x)-d = g*x*(G (c+g*x))^2-d := by
      rw [hP]
      ring
    _ = g*x*((G (c+g*x)/G c)*G c)^2-d := by rw [hc]
    _ = (x*(G (c+g*x)/G c)^2-1)*d := by
      rw [← hg]
      ring

/-- The cusp-one polynomial is the negative reflected cusp-zero polynomial,
    given the oddness identity for the Dickson function. -/
theorem cusp_reflection (D : K → K) (xi z : K)
    (hodd : ∀ t, D (-t) = -D t) :
    D z-2+4*xi = -(D (-z)+2-4*xi) := by
  rw [hodd]
  ring

end Rescaling

section Reduction

variable {R F : Type*} [CommRing R] [Field F]

/-- A normalized linear factor with coefficient in the kernel reduces to one. -/
theorem linear_reduction (f : R →+* F) (a x : R) (ha : f a = 0) :
    f (1+a*x) = 1 := by
  rw [map_add, map_one, map_mul, ha, zero_mul, add_zero]

/-- All normalized factors reduce to one, including repeated factors. -/
theorem product_reduction (f : R →+* F) (l : List R) (x : R)
    (h : ∀ a ∈ l, f a = 0) :
    f ((l.map (fun a => 1+a*x)).prod) = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : f a = 0 := h a (by simp)
      have hl : ∀ b ∈ l, f b = 0 := by
        intro b hb
        exact h b (by simp [hb])
      change f ((1+a*x)*((l.map (fun b => 1+b*x)).prod)) = 1
      rw [map_mul, linear_reduction f a x ha, ih hl, mul_one]

/-- The normalized twin equation at cusp zero reduces to X^2-1. -/
theorem twin_reduction_zero (f : R →+* F) (x H : R) (hH : f H = 1) :
    f (x^2*H-1) = (f x)^2-1 := by
  rw [map_sub, map_mul, map_pow, hH, mul_one, map_one]

/-- The normalized twin equation at cusp one reduces to 1-X^2. -/
theorem twin_reduction_one (f : R →+* F) (x H : R) (hH : f H = 1) :
    f (1-x^2*H) = 1-(f x)^2 := by
  rw [map_sub, map_one, map_mul, map_pow, hH, mul_one]

/-- The normalized simple equation reduces to X-1. -/
theorem simple_reduction (f : R →+* F) (x G : R) (hG : f G = 1) :
    f (x*G^2-1) = f x-1 := by
  rw [map_sub, map_mul, map_pow, hG, one_pow, mul_one, map_one]

/-- A root of the reduced quadratic has residue +1 or -1. -/
theorem reduced_twin_root (y : F) (h : y^2-1 = 0) :
    y = 1 ∨ y = -1 := by
  have hp : (y-1)*(y+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hp with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (by linear_combination h2)

/-- A root of either integral twin equation must have residue +1 or -1. -/
theorem integral_twin_root_residue (f : R →+* F) (x H : R)
    (hH : f H = 1) (h : x^2*H-1 = 0 ∨ 1-x^2*H = 0) :
    f x = 1 ∨ f x = -1 := by
  apply reduced_twin_root
  rcases h with h | h
  · rw [← twin_reduction_zero f x H hH, h, map_zero]
  · have he : 1-(f x)^2 = 0 := by
      rw [← twin_reduction_one f x H hH, h, map_zero]
    linear_combination -he

/-- A root of the integral simple equation has residue one. -/
theorem integral_simple_root_residue (f : R →+* F) (x G : R)
    (hG : f G = 1) (h : x*G^2-1 = 0) : f x = 1 := by
  apply sub_eq_zero.mp
  rw [← simple_reduction f x G hG, h, map_zero]

/-- Opposite residues are distinct in odd characteristic, and their
    difference has nonzero residue. -/
theorem opposite_residues (f : R →+* F) (xp xm : R)
    (h2 : (2 : F) ≠ 0) (hp : f xp = 1) (hm : f xm = -1) :
    f xp ≠ 0 ∧ f xm ≠ 0 ∧ f (xp-xm) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]
    exact one_ne_zero
  · rw [hm]
    exact neg_ne_zero.mpr one_ne_zero
  · rw [map_sub, hp, hm]
    intro h
    apply h2
    linear_combination h

/-- The two roots of X^2-1 satisfy the nonzero derivative-value
    condition, expressed here as the scalar 2*y. -/
theorem twin_derivative_value (y : F) (h2 : (2 : F) ≠ 0)
    (h : y = 1 ∨ y = -1) : 2*y ≠ 0 := by
  apply mul_ne_zero h2
  rcases h with h | h
  · rw [h]
    exact one_ne_zero
  · rw [h]
    exact neg_ne_zero.mpr one_ne_zero

end Reduction

section Depths

variable {K : Type*} [Field K]

/-- Taking valuations of a scaled pair once the two lifted coordinates
    and their difference are known to be units. -/
theorem twin_displacement_values (nu : K → ℚ)
    (hmul : ∀ u v : K, u ≠ 0 → v ≠ 0 → nu (u*v) = nu u+nu v)
    (c b xp xm : K) (hb : b ≠ 0) (hp : xp ≠ 0) (hm : xm ≠ 0)
    (hd : xp-xm ≠ 0) (hvp : nu xp = 0) (hvm : nu xm = 0)
    (hvd : nu (xp-xm) = 0) :
    nu ((c+b*xp)-c) = nu b ∧
    nu ((c+b*xm)-c) = nu b ∧
    nu ((c+b*xp)-(c+b*xm)) = nu b := by
  constructor
  · rw [show (c+b*xp)-c = b*xp by ring, hmul b xp hb hp, hvp, add_zero]
  constructor
  · rw [show (c+b*xm)-c = b*xm by ring, hmul b xm hb hm, hvm, add_zero]
  · rw [show (c+b*xp)-(c+b*xm) = b*(xp-xm) by ring,
      hmul b (xp-xm) hb hd, hvd, add_zero]

/-- Taking the valuation of a rescaled simple root with unit coordinate. -/
theorem simple_displacement_value (nu : K → ℚ)
    (hmul : ∀ u v : K, u ≠ 0 → v ≠ 0 → nu (u*v) = nu u+nu v)
    (c g x : K) (hg : g ≠ 0) (hx : x ≠ 0) (hv : nu x = 0) :
    nu ((c+g*x)-c) = nu g := by
  rw [show (c+g*x)-c = g*x by ring, hmul g x hg hx, hv, add_zero]

/-- Arithmetic count of the designated roots at odd degree. -/
theorem twin_root_count (N : ℕ) (h : N % 2 = 1) :
    2*((N-1)/2)+1 = N := by omega

end Depths

end PaperIIClean.Module10

#print axioms PaperIIClean.Module10.linear_ratio
#print axioms PaperIIClean.Module10.twin_rescale_zero
#print axioms PaperIIClean.Module10.twin_rescale_one
#print axioms PaperIIClean.Module10.simple_rescale
#print axioms PaperIIClean.Module10.cusp_reflection
#print axioms PaperIIClean.Module10.linear_reduction
#print axioms PaperIIClean.Module10.product_reduction
#print axioms PaperIIClean.Module10.twin_reduction_zero
#print axioms PaperIIClean.Module10.twin_reduction_one
#print axioms PaperIIClean.Module10.simple_reduction
#print axioms PaperIIClean.Module10.reduced_twin_root
#print axioms PaperIIClean.Module10.integral_twin_root_residue
#print axioms PaperIIClean.Module10.integral_simple_root_residue
#print axioms PaperIIClean.Module10.opposite_residues
#print axioms PaperIIClean.Module10.twin_derivative_value
#print axioms PaperIIClean.Module10.twin_displacement_values
#print axioms PaperIIClean.Module10.simple_displacement_value
#print axioms PaperIIClean.Module10.twin_root_count
