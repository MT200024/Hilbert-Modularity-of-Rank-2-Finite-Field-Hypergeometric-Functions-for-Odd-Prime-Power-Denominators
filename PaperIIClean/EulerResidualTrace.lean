import Mathlib.NumberTheory.JacobiSum.Basic

import Mathlib

/-!
Paper II, authoritative manuscript uploaded 2026-11-24.
Labels: lem:cyclotomic-local-facts, eq:integral-Euler-trace,
lem:Euler-trace-direct, prop:direct-residual.

Finite-field algebra and reduction of the Euler character sum only.
The geometric Frobenius trace comparison is not assumed as a global axiom.
-/

namespace PaperIIClean.Module7

open scoped BigOperators

section Support

variable {F : Type*} [Field F]

/-- The rational function R_t(x) of the manuscript. -/
noncomputable def eulerR (t x : F) : F :=
  x * (1 - t*x) / (1-x)

/-- The two zeros on the affine chart away from the pole. -/
theorem eulerR_zero_iff
    (t x : F) (ht : t ≠ 0) (hx : x ≠ 1) :
    eulerR t x = 0 ↔ x = 0 ∨ x = t⁻¹ := by
  have hd : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hi : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  constructor
  · intro h
    have hn : x * (1-t*x) = 0 := by
      unfold eulerR at h
      simpa only [zero_mul] using (div_eq_iff hd).mp h
    rcases mul_eq_zero.mp hn with hz | hz
    · exact Or.inl hz
    · right
      have htx : t*x = 1 := (sub_eq_zero.mp hz).symm
      apply mul_left_cancel₀ ht
      exact htx.trans hi.symm
  · rintro (rfl | rfl)
    · simp [eulerR]
    · simp [eulerR, hi]

variable [Fintype F]

/-- The affine summation domain: the pole x=1 is omitted. -/
noncomputable def affineDomain : Finset F := by
  classical
  exact Finset.univ.erase 1

/-- The unramified affine points: omit 1, 0 and t^{-1}. -/
noncomputable def eulerSupport (t : F) : Finset F := by
  classical
  exact ((affineDomain : Finset F).erase 0).erase t⁻¹

theorem mem_eulerSupport (t x : F) :
    x ∈ eulerSupport t ↔
      x ≠ t⁻¹ ∧ x ≠ 0 ∧ x ≠ 1 := by
  classical
  simp [eulerSupport, affineDomain]

theorem eulerSupport_subset (t : F) :
    eulerSupport t ⊆ (affineDomain : Finset F) := by
  classical
  intro x hx
  have h := (mem_eulerSupport t x).mp hx
  simpa [affineDomain] using h.2.2

/-- Exactly q-3 summation points survive for t not equal to 0 or 1. -/
theorem eulerSupport_card_add_three
    (t : F) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    (eulerSupport t).card + 3 = Fintype.card F := by
  classical
  have hi0 : t⁻¹ ≠ 0 := inv_ne_zero ht
  have hi1 : t⁻¹ ≠ 1 := by
    intro h
    apply ht1
    simpa using congrArg (fun z : F => z⁻¹) h
  have h1 : (1 : F) ∈ (Finset.univ : Finset F) :=
    Finset.mem_univ _
  have h0 : (0 : F) ∈ (affineDomain : Finset F) := by
    simp [affineDomain]
  have hi : t⁻¹ ∈ (affineDomain : Finset F).erase 0 := by
    simp [affineDomain, hi0, hi1]
  have c1 := Finset.card_erase_add_one h1
  have c0 := Finset.card_erase_add_one h0
  have ci := Finset.card_erase_add_one hi
  change (eulerSupport t).card + 1 =
    ((affineDomain : Finset F).erase 0).card at ci
  change (affineDomain : Finset F).card + 1 =
    (Finset.univ : Finset F).card at c1
  rw [Finset.card_univ] at c1
  omega

theorem eulerSupport_card
    (t : F) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    (eulerSupport t).card = Fintype.card F - 3 := by
  have h := eulerSupport_card_add_three t ht ht1
  omega

end Support

section Reduction

variable {F k : Type*} [Field F] [Fintype F] [Field k]
variable {p : ℕ} [Fact (Nat.Prime p)] [CharP k p]

/-- In characteristic p a p-power root of unity is 1. -/
theorem prime_power_root_eq_one
    (z : k) (a : ℕ) (h : z^(p^a) = 1) :
    z = 1 := by
  have hz : (z-1)^(p^a) = 0 := by
    rw [sub_pow_char_pow z 1 a, h, one_pow, sub_self]
  by_contra hne
  exact (pow_ne_zero _ (sub_ne_zero.mpr hne)) hz

/-- The reduced Euler sum, with zero-extended character values. -/
noncomputable def reducedEulerSum
    (A : F → k) (t : F) : k :=
  -(∑ x ∈ (affineDomain : Finset F), A (eulerR t x))

omit [Fintype F] in
/-- A nonzero argument has reduced character value 1. -/
theorem reduced_character_one
    (A : F → k) (a : ℕ)
    (hpow : ∀ y : F, y ≠ 0 → A y ^ (p^a) = 1)
    {y : F} (hy : y ≠ 0) :
    A y = 1 :=
  prime_power_root_eq_one (A y) a (hpow y hy)

/-- Count the terms after reducing an order-dividing-p^a character. -/
theorem reducedEulerSum_count
    (A : F → k) (t : F) (a : ℕ)
    (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hzero : A 0 = 0)
    (hpow : ∀ y : F, y ≠ 0 → A y ^ (p^a) = 1) :
    reducedEulerSum A t =
      -((Fintype.card F - 3 : ℕ) : k) := by
  classical
  have hs : ∀ x ∈ eulerSupport t,
      A (eulerR t x) = 1 := by
    intro x hx
    have hm := (mem_eulerSupport t x).mp hx
    apply reduced_character_one A a hpow
    intro h
    rcases (eulerR_zero_iff t x ht hm.2.2).mp h with h0 | hi
    · exact hm.2.1 h0
    · exact hm.1 hi
  have hz : ∀ x ∈ (affineDomain : Finset F),
      x ∉ eulerSupport t → A (eulerR t x) = 0 := by
    intro x hx hnot
    have hx1 : x ≠ 1 := by
      simpa [affineDomain] using hx
    have hr : eulerR t x = 0 := by
      apply (eulerR_zero_iff t x ht hx1).mpr
      by_contra hn
      push Not at hn
      exact hnot ((mem_eulerSupport t x).mpr
        ⟨hn.2, hn.1, hx1⟩)
    rw [hr, hzero]
  have hsum :
      (∑ x ∈ eulerSupport t, A (eulerR t x)) =
        ∑ x ∈ (affineDomain : Finset F), A (eulerR t x) :=
    Finset.sum_subset (eulerSupport_subset t) hz
  unfold reducedEulerSum
  rw [← hsum]
  have heq :
      (∑ x ∈ eulerSupport t, A (eulerR t x)) =
        ∑ _x ∈ eulerSupport t, (1 : k) :=
    Finset.sum_congr rfl hs
  rw [heq, Finset.sum_const, nsmul_eq_mul,
    mul_one, eulerSupport_card t ht ht1]

omit [Fact (Nat.Prime p)] in
/-- p divides q-1, so the image of q in the coefficient residue field is 1. -/
theorem card_cast_one
    (q : ℕ) (hq : 1 ≤ q) (hd : p ∣ q-1) :
    (q : k) = 1 := by
  obtain ⟨r, hr⟩ := hd
  have hqr : q = p*r+1 := by omega
  rw [hqr, Nat.cast_add, Nat.cast_mul,
    CharP.cast_eq_zero k p, zero_mul, zero_add, Nat.cast_one]

/-- Residual trace calculation in Proposition direct-residual. -/
theorem reducedEulerSum_eq_two
    (A : F → k) (t : F) (a : ℕ)
    (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hzero : A 0 = 0)
    (hpow : ∀ y : F, y ≠ 0 → A y ^ (p^a) = 1)
    (hd : p ∣ Fintype.card F - 1) :
    reducedEulerSum A t = 2 := by
  have hc := eulerSupport_card_add_three t ht ht1
  have hq : 3 ≤ Fintype.card F := by omega
  have hq1 : 1 ≤ Fintype.card F := by omega
  have hcast : (Fintype.card F : k) = 1 :=
    card_cast_one (p := p) _ hq1 hd
  rw [reducedEulerSum_count A t a ht ht1 hzero hpow,
    Nat.cast_sub hq, hcast]
  ring

end Reduction

end PaperIIClean.Module7

#print axioms PaperIIClean.Module7.eulerR_zero_iff
#print axioms PaperIIClean.Module7.mem_eulerSupport
#print axioms PaperIIClean.Module7.eulerSupport_subset
#print axioms PaperIIClean.Module7.eulerSupport_card_add_three
#print axioms PaperIIClean.Module7.eulerSupport_card
#print axioms PaperIIClean.Module7.prime_power_root_eq_one
#print axioms PaperIIClean.Module7.reduced_character_one
#print axioms PaperIIClean.Module7.reducedEulerSum_count
#print axioms PaperIIClean.Module7.card_cast_one
#print axioms PaperIIClean.Module7.reducedEulerSum_eq_two

/-! lem:Euler-trace-direct. The finite weighted fixed-point calculation
in characteristic zero. The deck-indexed counts must come from the
geometric Frobenius fixed-point formula; the geometry and Fourier/Gauss
sum comparison are separate obligations. -/
namespace PaperIIClean.Manuscript.EulerTrace
open scoped BigOperators
noncomputable section
variable {E Z F : Type*} [Field E] [CharZero E] [Fintype Z] [DecidableEq Z]
  [Field F] [Fintype F]

theorem unramified_projector_weight (N : ℕ) (hN : N ≠ 0)
    (weight : Z → E) (z : Z) (count : Z → ℕ)
    (hc : ∀ j, count j = if j = z then N else 0) :
    (N : E)⁻¹ * (∑ j, weight j * (count j : E)) = weight z := by
  classical
  have hsum : (∑ j, weight j * (count j : E)) = weight z * (N : E) := by
    rw [Finset.sum_eq_single z]
    · rw [hc z,if_pos rfl]
    · intro j hj hne
      rw [hc j,if_neg hne,Nat.cast_zero,mul_zero]
    · simp
  rw [hsum]
  have hn : (N : E) ≠ 0 := by exact_mod_cast hN
  calc
    (N : E)⁻¹ * (weight z * (N : E)) =
        weight z * ((N : E)⁻¹ * (N : E)) := by ring
    _ = weight z := by rw [inv_mul_cancel₀ hn,mul_one]

theorem branch_projector_weight (N : ℕ) (weight : Z → E)
    (hw : ∑ j, weight j = 0) :
    (N : E)⁻¹ * (∑ j, weight j * (1 : E)) = 0 := by
  simp [hw]

/-- The integral affine Euler sum is exactly the weighted sum over
the unramified fibres. The negative sign is the degree-one trace
sign, while the branch fibres have zero total projector weight. -/
theorem euler_sum_from_fixed_point_weights (N : ℕ) (hN : N ≠ 0)
    (t : F) (ht : t ≠ 0) (A : F → E) (hzero : A 0 = 0)
    (weight : Z → E) (choice : F → Z) (count : F → Z → ℕ)
    (hc : ∀ x ∈ Module7.eulerSupport t, ∀ j,
      count x j = if j = choice x then N else 0)
    (hw : ∀ x ∈ Module7.eulerSupport t,
      weight (choice x) = A (Module7.eulerR t x)) :
    -(∑ x ∈ Module7.eulerSupport t,
        (N : E)⁻¹ * (∑ j, weight j * (count x j : E))) =
      -(∑ x ∈ (Module7.affineDomain : Finset F), A (Module7.eulerR t x)) := by
  classical
  have hsum :
      (∑ x ∈ Module7.eulerSupport t,
        (N : E)⁻¹ * (∑ j, weight j * (count x j : E))) =
      ∑ x ∈ Module7.eulerSupport t, A (Module7.eulerR t x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact (unramified_projector_weight N hN weight (choice x) (count x)
      (hc x hx)).trans (hw x hx)
  rw [hsum]
  congr 1
  apply Finset.sum_subset (Module7.eulerSupport_subset t)
  intro x hx hnot
  have hx1 : x ≠ 1 := by simpa [Module7.affineDomain] using hx
  have hr : Module7.eulerR t x = 0 := by
    apply (Module7.eulerR_zero_iff t x ht hx1).mpr
    by_contra hn
    push Not at hn
    exact hnot ((Module7.mem_eulerSupport t x).mpr ⟨hn.2,hn.1,hx1⟩)
  rw [hr,hzero]

end
end PaperIIClean.Manuscript.EulerTrace
#print axioms PaperIIClean.Manuscript.EulerTrace.unramified_projector_weight
#print axioms PaperIIClean.Manuscript.EulerTrace.euler_sum_from_fixed_point_weights


/-! Independent finite-field normalization track (#5 and #20).
Use Mathlib's actual multiplicative and additive characters and
Gauss/Jacobi sums, rather than arbitrary tables of values.
The Fourier reindexing and geometric trace comparison remain open. -/
namespace PaperIIClean.Manuscript.EulerTrace
noncomputable section
variable {F E : Type*} [Field F] [Fintype F] [Field E] [CharZero E]

theorem actual_gauss_reflection (A : MulChar F E)
    (hA : A ≠ 1) (theta : AddChar F E) (htheta : theta.IsPrimitive) :
    _root_.gaussSum A theta * _root_.gaussSum A⁻¹ theta =
      A (-1) * (Fintype.card F : E) := by
  have hp : A ^ (orderOf A - 1) = A⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ', Nat.sub_one_add_one_eq_of_pos A.orderOf_pos, pow_orderOf_eq_one]
  simpa only [hp] using gaussSum_mul_gaussSum_pow_orderOf_sub_one hA htheta

theorem actual_gauss_nonzero (A : MulChar F E)
    (hA : A ≠ 1) (theta : AddChar F E) (htheta : theta.IsPrimitive) :
    _root_.gaussSum A theta ≠ 0 :=
  gaussSum_ne_zero_of_nontrivial (by exact_mod_cast Fintype.card_ne_zero) hA htheta

theorem actual_trivial_fourier_jacobi (A : MulChar F E)
    (hA : A ≠ 1) (hneg : A (-1) = 1) :
    -jacobiSum A A⁻¹ * jacobiSum (1 : MulChar F E) A = -1 := by
  rw [jacobiSum_nontrivial_inv hA,jacobiSum_one_nontrivial hA,hneg]
  norm_num

theorem actual_nontrivial_jacobi_formula
    (A B : MulChar F E) (hAB : A*B ≠ 1)
    (theta : AddChar F E) (htheta : theta.IsPrimitive) :
    jacobiSum A B =
      _root_.gaussSum A theta * _root_.gaussSum B theta /
        _root_.gaussSum (A*B) theta :=
  jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum
    (by exact_mod_cast Fintype.card_ne_zero) hAB htheta

/-- The algebraic cancellation of the two reflected Gauss factors
in the generic Fourier coefficient. No nonzero denominators are
silently assumed. -/
theorem generic_fourier_gauss_cancellation
    (q a b c d e f : E) (hq : q ≠ 0)
    (hab : a*b = q) (hce : c*e = q) (hdf : d*f = q) :
    -(a*b*c)/(e*f) = -(c^2*d)/q := by
  have he : e ≠ 0 := by intro h; rw [h,mul_zero] at hce; exact hq hce.symm
  have hf : f ≠ 0 := by intro h; rw [h,mul_zero] at hdf; exact hq hdf.symm
  apply (div_eq_div_iff (mul_ne_zero he hf) hq).mpr
  calc
    -(a*b*c)*q = -(q^2*c) := by rw [hab]; ring
    _ = -(c^2*d)*(e*f) := by
      calc
        -(q^2*c) = -(q*q*c) := by ring
        _ = -((c*e)*(d*f)*c) := by rw [hce,hdf]
        _ = _ := by ring

end
end PaperIIClean.Manuscript.EulerTrace
#print axioms PaperIIClean.Manuscript.EulerTrace.actual_gauss_reflection
#print axioms PaperIIClean.Manuscript.EulerTrace.actual_gauss_nonzero
#print axioms PaperIIClean.Manuscript.EulerTrace.actual_trivial_fourier_jacobi
#print axioms PaperIIClean.Manuscript.EulerTrace.actual_nontrivial_jacobi_formula
#print axioms PaperIIClean.Manuscript.EulerTrace.generic_fourier_gauss_cancellation
