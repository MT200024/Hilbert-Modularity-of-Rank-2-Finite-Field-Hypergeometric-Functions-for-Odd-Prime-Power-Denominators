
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
