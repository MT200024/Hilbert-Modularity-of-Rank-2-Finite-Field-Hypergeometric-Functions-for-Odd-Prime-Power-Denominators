import DicksonQuotientDescent
namespace PaperIIExternal.Prop15
noncomputable section
open Finset
variable {K V E I : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
variable {T F : ℕ → Type*} [∀ p, AddCommGroup (T p)] [∀ p, Module K (T p)]
  [∀ p, AddCommGroup (F p)] [∀ p, Module K (F p)]

/- Conditional comparison for all prime divisors. Only upstairs
characters must span. The two degree laws imply the needed injections. -/
set_option maxHeartbeats 2000000 in
theorem primitive_from_euler (N : ℕ) (hN : N ≠ 0)
    (push : E →ₗ[K] V) (liftV : V →ₗ[K] E)
    (pushOld : ∀ p, F p →ₗ[K] T p) (liftW : ∀ p, T p →ₗ[K] F p)
    (up : ∀ p, F p →ₗ[K] E) (down : ∀ p, E →ₗ[K] F p)
    (pull : ∀ p, T p →ₗ[K] V) (q : ∀ p, V →ₗ[K] T p)
    (s : E →ₗ[K] E) (t : ∀ p, F p →ₗ[K] F p)
    (deck : ℕ → ℕ → E →ₗ[K] E) (z : ℕ → K)
    (x : I → E) (m : I → ℕ)
    (span : Submodule.span K (Set.range x) = ⊤)
    (deg : ∀ v, push (liftV v) = (2 : K) • v)
    (inv : ∀ y, liftV (push y) = y + s y)
    (laws : ∀ p, Nat.Prime p → p ∣ N →
      IsPrimitiveRoot (z p) p ∧
      (∀ w, q p (pull p w) = (p : K) • w) ∧
      (∀ w, liftV (pull p w) = up p (liftW p w)) ∧
      (∀ y, q p (push y) = pushOld p (down p y)) ∧
      (∀ y, up p (t p y) = s (up p y)) ∧
      (∀ y, liftW p (pushOld p y) = y + t p y) ∧
      (∀ y, up p (down p y) = ∑ j ∈ range p, deck p j y) ∧
      (∀ i j, deck p j (x i) = ((z p)^m i)^j • x i)) :
    primitiveSpace N q = Submodule.span K {y | ∃ i, push (x i) = y ∧ N.Coprime (m i)} := by
  have two : (2 : K) ≠ 0 := by norm_num
  have inj : Function.Injective liftV := by
    intro a b h
    have e := (deg a).symm.trans ((congrArg push h).trans (deg b))
    simpa only [smul_smul,inv_mul_cancel₀ two,one_smul] using congrArg (fun v : V => (2 : K)⁻¹ • v) e
  let S := Submodule.span K (Set.range (fun i => push (x i)))
  have hs : S = ⊤ := by
    have le : Submodule.span K (Set.range x) ≤ S.comap push := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change push (x i) ∈ S
      apply Submodule.subset_span
      exact ⟨i,rfl⟩
    rw [span] at le
    apply top_unique
    intro v _
    have hv : push (liftV v) ∈ S := le (by simp : liftV v ∈ (⊤ : Submodule K E))
    rw [deg] at hv
    simpa only [smul_smul,inv_mul_cancel₀ two,one_smul] using S.smul_mem (2 : K)⁻¹ hv
  refine primitive_eq_coprime_span N hN q pull (fun i => push (x i)) m hs ?_ ?_
  · intro p hp hd a b h
    have e := (laws p hp hd).2.1
    have ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
    have he := (e a).symm.trans ((congrArg (q p) h).trans (e b))
    simpa only [smul_smul,inv_mul_cancel₀ ne,one_smul] using congrArg (fun v : T p => (p : K)⁻¹ • v) he
  · intro p hp hd i
    obtain ⟨hz,_,sq,r,eq,io,cy,lab⟩ := laws p hp hd
    exact quotient_trace_on_push hz push liftV (pushOld p) (liftW p) (up p) (down p)
      (pull p) (q p) s (t p) (deck p) inj sq r eq inv io cy (m i) (x i) (lab i)
end
end PaperIIExternal.Prop15
#print axioms PaperIIExternal.Prop15.primitive_from_euler
