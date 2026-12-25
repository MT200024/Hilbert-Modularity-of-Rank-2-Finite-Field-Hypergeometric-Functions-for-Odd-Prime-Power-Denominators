import Mathlib

/-! Definition 16, character calculation after scalar extension.
The geometric identification of pullback after norm with the deck sum
is an explicit input to the final lemma. -/
namespace PaperIIExternal.Prop15
open Finset
noncomputable section
variable {K V W : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem character_sum {p : ℕ} {z : K} (hz : IsPrimitiveRoot z p) (m : ℕ) :
    (∑ i ∈ range p, (z^m)^i) = if p ∣ m then (p : K) else 0 := by
  split
  next h => simp [(hz.pow_eq_one_iff_dvd m).mpr h]
  next h =>
    have hn := mt (hz.pow_eq_one_iff_dvd m).mp h
    have e : (∑ i ∈ range p, (z^m)^i) * (z^m-1) = 0 := by
      rw [geom_sum_mul, ← pow_mul, Nat.mul_comm m p, pow_mul, hz.pow_eq_one,
        one_pow, sub_self]
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hn)

def newOperator (p : ℕ) (pull : W →ₗ[K] V) (norm : V →ₗ[K] W) : V →ₗ[K] V :=
  (p : K) • LinearMap.id - pull.comp norm

theorem new_range_eq_kernel {p : ℕ} (hp : 0 < p)
    (pull : W →ₗ[K] V) (norm : V →ₗ[K] W)
    (degree : ∀ w, norm (pull w) = (p : K) • w) :
    (newOperator p pull norm).range = norm.ker := by
  have hn : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    change norm ((p : K) • x - pull (norm x)) = 0
    rw [map_sub, map_smul, degree, sub_self]
  · intro hv
    refine ⟨(p : K)⁻¹ • v, ?_⟩
    change (p : K) • ((p : K)⁻¹ • v) - pull (norm ((p : K)⁻¹ • v)) = v
    rw [map_smul, hv, smul_zero, map_zero, sub_zero, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem new_on_character {p : ℕ} {z : K} (hz : IsPrimitiveRoot z p)
    (pull : W →ₗ[K] V) (norm : V →ₗ[K] W) (deck : ℕ → V →ₗ[K] V)
    (transfer : ∀ x, pull (norm x) = ∑ i ∈ range p, deck i x)
    (m : ℕ) (v : V) (label : ∀ i, deck i v = (z^m)^i • v) :
    newOperator p pull norm v = if p ∣ m then 0 else (p : K) • v := by
  change (p : K) • v - pull (norm v) = _
  rw [transfer]
  simp only [label, ← Finset.sum_smul, character_sum hz m]
  split <;> simp

theorem new_membership_iff {p : ℕ} {z : K} (hp : 0 < p) (hz : IsPrimitiveRoot z p)
    (pull : W →ₗ[K] V) (norm : V →ₗ[K] W) (deck : ℕ → V →ₗ[K] V)
    (degree : ∀ w, norm (pull w) = (p : K) • w)
    (transfer : ∀ x, pull (norm x) = ∑ i ∈ range p, deck i x)
    (m : ℕ) (v : V) (hv : v ≠ 0) (label : ∀ i, deck i v = (z^m)^i • v) :
    v ∈ (newOperator p pull norm).range ↔ ¬ p ∣ m := by
  have hn : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have e := new_on_character hz pull norm deck transfer m v label
  constructor
  · intro h hm
    rw [new_range_eq_kernel hp pull norm degree, LinearMap.mem_ker] at h
    rw [if_pos hm] at e
    change (p : K) • v - pull (norm v) = 0 at e
    rw [h, map_zero, sub_zero] at e
    exact (smul_ne_zero hn hv) e
  · intro hm
    rw [if_neg hm] at e
    refine ⟨(p : K)⁻¹ • v, ?_⟩
    rw [map_smul, e, smul_smul, inv_mul_cancel₀ hn, one_smul]
end
end PaperIIExternal.Prop15

#print axioms PaperIIExternal.Prop15.character_sum
#print axioms PaperIIExternal.Prop15.newOperator
#print axioms PaperIIExternal.Prop15.new_range_eq_kernel
#print axioms PaperIIExternal.Prop15.new_on_character
#print axioms PaperIIExternal.Prop15.new_membership_iff
