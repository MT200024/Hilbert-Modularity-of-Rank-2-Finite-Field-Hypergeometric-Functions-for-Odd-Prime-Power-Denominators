import DicksonPrimitiveLabels

/-! Work upstairs on the Euler realization. Single deck transformations
need not act on the inversion quotient. Push eigenvectors forward, and
use only the sum of deck transformations in the transfer calculation. -/
namespace PaperIIExternal.Prop15
noncomputable section
open Finset
variable {K V E W F : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
  [AddCommGroup W] [Module K W] [AddCommGroup F] [Module K F]

/-- E and F are the two Euler spaces, V and W their inversion quotients.
Only Euler transfer and quadratic transfer enter the proof. -/
theorem quotient_trace_on_push {p : ℕ} {z : K} (hz : IsPrimitiveRoot z p)
    (push : E →ₗ[K] V) (liftV : V →ₗ[K] E)
    (pushOld : F →ₗ[K] W) (liftW : W →ₗ[K] F)
    (up : F →ₗ[K] E) (down : E →ₗ[K] F)
    (pull : W →ₗ[K] V) (q : V →ₗ[K] W)
    (s : E →ₗ[K] E) (t : F →ₗ[K] F) (deck : ℕ → E →ₗ[K] E)
    (inj : Function.Injective liftV)
    (pullSquare : ∀ w, liftV (pull w) = up (liftW w))
    (normSquare : ∀ x, q (push x) = pushOld (down x))
    (equiv : ∀ y, up (t y) = s (up y))
    (inv : ∀ x, liftV (push x) = x + s x)
    (invOld : ∀ y, liftW (pushOld y) = y + t y)
    (cyclic : ∀ x, up (down x) = ∑ j ∈ range p, deck j x)
    (m : ℕ) (x : E) (label : ∀ j, deck j x = ((z^m)^j) • x) :
    pull (q (push x)) = if p ∣ m then (p : K) • push x else 0 := by
  apply inj
  rw [pullSquare, normSquare, invOld, map_add, equiv, cyclic]
  simp only [label, ← Finset.sum_smul, character_sum hz m]
  split <;> simp [inv, smul_add]

variable {T : ℕ → Type*} [∀ p, AddCommGroup (T p)] [∀ p, Module K (T p)]
variable {I : Type*}

set_option maxHeartbeats 1000000 in
/-- Strip the old labels one prime at a time. No independence of the
pushed generators, choice of basis, or global commutativity is assumed. -/
theorem restrict_to_new_labels (S : Finset ℕ)
    (q : ∀ p, V →ₗ[K] T p) (pull : ∀ p, T p →ₗ[K] V)
    (v : I → V) (m : I → ℕ)
    (spanning : Submodule.span K (Set.range v) = ⊤)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (action : ∀ p ∈ S, ∀ i,
      pull p (q p (v i)) = if p ∣ m i then (p : K) • v i else 0)
    (x : V) (hx : ∀ p ∈ S, q p x = 0) :
    x ∈ Submodule.span K {y | ∃ i, v i = y ∧ ∀ p ∈ S, ¬ p ∣ m i} := by
  induction S using Finset.induction_on with
  | empty =>
    have h : Set.range v ⊆ {y | ∃ i, v i = y ∧ ∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ m i} := by
      rintro _ ⟨i,rfl⟩
      exact ⟨i,rfl,by simp⟩
    have ha : x ∈ Submodule.span K (Set.range v) := by rw [spanning]; simp
    exact Submodule.span_mono h ha
  | @insert p S hp ih =>
    have pos := (primes p (mem_insert_self _ _)).pos
    have hn : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
    have prev := ih (fun r hr => primes r (mem_insert.mpr (Or.inr hr)))
      (fun r hr => action r (mem_insert.mpr (Or.inr hr))) (fun r hr => hx r (mem_insert.mpr (Or.inr hr)))
    let A := Submodule.span K {y | ∃ i, v i = y ∧ ∀ r ∈ insert p S, ¬ r ∣ m i}
    let P := newOperator p (pull p) (q p)
    have h : Submodule.span K {y | ∃ i, v i = y ∧ ∀ r ∈ S, ¬ r ∣ m i} ≤
        A.comap P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl,hi⟩
      change (p : K) • v i - pull p (q p (v i)) ∈ A
      rw [action p (mem_insert_self _ _) i]
      by_cases hd : p ∣ m i
      · rw [if_pos hd, sub_self]
        exact A.zero_mem
      · rw [if_neg hd, sub_zero]
        apply A.smul_mem
        apply Submodule.subset_span
        refine ⟨i,rfl,?_⟩
        intro r hr
        rcases mem_insert.mp hr with rfl | hr
        · exact hd
        · exact hi r hr
    have hpx : (p : K) • x - pull p (q p x) ∈ A := h prev
    rw [hx p (mem_insert_self _ _), map_zero, sub_zero] at hpx
    have hback := A.smul_mem (p : K)⁻¹ hpx
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at hback
    exact hback

/-- Equality with the full primitive subspace, including non-eigenvectors.
The action premise is the conclusion of quotient_trace_on_push for
generators pushed from the Euler realization. -/
theorem primitive_eq_coprime_span (N : ℕ) (hN : N ≠ 0)
    (q : ∀ p, V →ₗ[K] T p) (pull : ∀ p, T p →ₗ[K] V)
    (v : I → V) (m : I → ℕ)
    (spanning : Submodule.span K (Set.range v) = ⊤)
    (inj : ∀ p, Nat.Prime p → p ∣ N → Function.Injective (pull p))
    (action : ∀ p, Nat.Prime p → p ∣ N → ∀ i,
      pull p (q p (v i)) = if p ∣ m i then (p : K) • v i else 0) :
    primitiveSpace N q = Submodule.span K {y | ∃ i, v i = y ∧ N.Coprime (m i)} := by
  apply le_antisymm
  · intro x hx
    have h := (mem_primitiveSpace N q x).mp hx
    have hs := restrict_to_new_labels N.primeFactors q pull v m spanning
      (fun p hp => (Nat.mem_primeFactors.mp hp).1)
      (fun p hp => action p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1)
      x (fun p hp => h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1)
    refine Submodule.span_mono ?_ hs
    rintro _ ⟨i,rfl,hi⟩
    exact ⟨i,rfl,Nat.coprime_of_dvd (fun p hp hd => hi p (Nat.mem_primeFactors.mpr ⟨hp,hd,hN⟩))⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl,hi⟩
    apply (mem_primitiveSpace N q (v i)).mpr
    intro p hp hd
    apply inj p hp hd
    have hn : ¬ p ∣ m i := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd h hi
    rw [action p hp hd i, if_neg hn, map_zero]
end
end PaperIIExternal.Prop15
#print axioms PaperIIExternal.Prop15.quotient_trace_on_push
#print axioms PaperIIExternal.Prop15.restrict_to_new_labels
#print axioms PaperIIExternal.Prop15.primitive_eq_coprime_span
