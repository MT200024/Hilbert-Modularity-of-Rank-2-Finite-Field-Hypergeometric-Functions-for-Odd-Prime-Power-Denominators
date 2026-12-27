import DicksonQuotientDescent

/- Construct the simultaneous projector, including at levels with
several distinct prime divisors. The action hypothesis is obtained
from quotient_trace_on_push after realizing the geometric maps. -/
namespace PaperIIExternal.Prop15
noncomputable section
open Finset
variable {K V I : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {T : ℕ → Type*} [∀ p, AddCommGroup (T p)] [∀ p, Module K (T p)]
set_option maxHeartbeats 3000000

def screen {W : Type*} [AddCommGroup W] [Module K W] (p : ℕ) (pull : W →ₗ[K] V) (q : V →ₗ[K] W) : V →ₗ[K] V :=
  LinearMap.id - (p : K)⁻¹ • pull.comp q

theorem filter_projector (S : Finset ℕ) (q : ∀ p, V →ₗ[K] T p)
    (pull : ∀ p, T p →ₗ[K] V) (v : I → V) (m : I → ℕ)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (action : ∀ p ∈ S, ∀ i,
      pull p (q p (v i)) = if p ∣ m i then (p : K) • v i else 0) :
    ∃ P : V →ₗ[K] V,
      (∀ i, (∀ p ∈ S, ¬ p ∣ m i) → P (v i) = v i) ∧
      (∀ i, ∀ p ∈ S, p ∣ m i → P (v i) = 0) ∧
      ∀ x, (∀ p ∈ S, q p x = 0) → P x = x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨LinearMap.id,by simp,by simp,by simp⟩
  | @insert p S hp ih =>
    obtain ⟨P,good,bad,fixP⟩ := ih
      (fun r hr => primes r (mem_insert.mpr (Or.inr hr)))
      (fun r hr => action r (mem_insert.mpr (Or.inr hr)))
    have h : p ∈ insert p S := mem_insert_self _ _
    have ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (primes p h).pos.ne'
    refine ⟨P.comp (screen p (pull p) (q p)), ?_, ?_, ?_⟩
    · intro i hi
      change P (v i - (p : K)⁻¹ • pull p (q p (v i))) = _
      rw [action p h i, if_neg (hi p h),smul_zero,sub_zero]
      exact good i (fun r hr => hi r (mem_insert.mpr (Or.inr hr)))
    · intro i r hr hd
      change P (v i - (p : K)⁻¹ • pull p (q p (v i))) = _
      rw [action p h i]
      by_cases e : p ∣ m i
      · rw [if_pos e,smul_smul,inv_mul_cancel₀ ne,one_smul,sub_self,map_zero]
      · rw [if_neg e,smul_zero,sub_zero]
        rcases mem_insert.mp hr with rfl | hS
        · exact (e hd).elim
        · exact bad i r hS hd
    · intro x hx
      change P (x - (p : K)⁻¹ • pull p (q p x)) = _
      rw [hx p h,map_zero,smul_zero,sub_zero]
      exact fixP x (fun r hr => hx r (mem_insert.mpr (Or.inr hr)))

theorem simultaneous_primitive_projector (N : ℕ) (hN : N ≠ 0)
    (q : ∀ p, V →ₗ[K] T p) (pull : ∀ p, T p →ₗ[K] V)
    (v : I → V) (m : I → ℕ)
    (spanning : Submodule.span K (Set.range v) = ⊤)
    (inj : ∀ p, Nat.Prime p → p ∣ N → Function.Injective (pull p))
    (action : ∀ p, Nat.Prime p → p ∣ N → ∀ i,
      pull p (q p (v i)) = if p ∣ m i then (p : K) • v i else 0) :
    ∃ P : V →ₗ[K] V, P.comp P = P ∧ P.range = primitiveSpace N q ∧
      P.range = Submodule.span K {y | ∃ i, v i = y ∧ N.Coprime (m i)} ∧
      ∀ i, P (v i) = if N.Coprime (m i) then v i else 0 := by
  obtain ⟨P,good,bad,fixP⟩ := filter_projector N.primeFactors q pull v m
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (fun p hp => action p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1)
  have label (i : I) : P (v i) = if N.Coprime (m i) then v i else 0 := by
    split
    next h =>
      exact good i (fun p hp hd =>
        Nat.not_coprime_of_dvd_of_dvd (Nat.mem_primeFactors.mp hp).1.one_lt
          (Nat.mem_primeFactors.mp hp).2.1 hd h)
    next h =>
      by_contra hn
      apply h
      exact Nat.coprime_of_dvd (fun p hp hd he =>
        hn (bad i p (Nat.mem_primeFactors.mpr ⟨hp,hd,hN⟩) he))
  have eq := primitive_eq_coprime_span N hN q pull v m spanning inj action
  have all : ∀ x, P x ∈ primitiveSpace N q := by
    have le : Submodule.span K (Set.range v) ≤ (primitiveSpace N q).comap P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change P (v i) ∈ primitiveSpace N q
      rw [label,eq]
      split
      next h => exact Submodule.subset_span ⟨i,rfl,h⟩
      next => exact Submodule.zero_mem _
    rw [spanning] at le
    exact fun x => le (by simp : x ∈ (⊤ : Submodule K V))
  have fixed (x : V) (hx : x ∈ primitiveSpace N q) : P x = x :=
    fixP x (fun p hp => (mem_primitiveSpace N q x).mp hx p
      (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1)
  have range_eq : P.range = primitiveSpace N q := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact all x
    · intro x hx
      exact ⟨x,fixed x hx⟩
  exact ⟨P,LinearMap.ext (fun x => fixed (P x) (all x)),range_eq,range_eq.trans eq,label⟩
/-- At adjacent prime powers the rank contribution of the old space
is forced by the degree law. This applies to a realization in which
the ranks are twice the two Jacobian dimensions, including level one. -/
theorem prime_power_new_rank {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]
    {p : ℕ} (hp : p.Prime) (a : ℕ)
    (pull : W →ₗ[K] V) (q : V →ₗ[K] W)
    (deg : ∀ w, q (pull w) = (p : K) • w)
    (topRank : Module.finrank K V = p^(a+1)-1)
    (oldRank : Module.finrank K W = p^a-1) :
    Module.finrank K (newOperator p pull q).range = Nat.totient (p^(a+1)) := by
  have nz : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have sur : Function.Surjective q := by
    intro w
    exact ⟨(p : K)⁻¹ • pull w, by rw [map_smul,deg,smul_smul,inv_mul_cancel₀ nz,one_smul]⟩
  have h := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur] at h
  simp [topRank,oldRank] at h
  rw [new_range_eq_kernel hp.pos pull q deg, Nat.totient_prime_pow_succ hp,
    Nat.mul_sub, mul_one, ← pow_succ]
  have h0 := pow_pos hp.pos a
  have h1 := pow_pos hp.pos (a+1)
  omega

section
variable {E : Type*} [AddCommGroup E] [Module K E]
variable {F : ℕ → Type*} [∀ p, AddCommGroup (F p)] [∀ p, Module K (F p)]

set_option maxHeartbeats 2000000 in
theorem projector_from_euler (N : ℕ) (hN : N ≠ 0)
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
    ∃ P : V →ₗ[K] V, P.comp P = P ∧ P.range = primitiveSpace N q ∧
      P.range = Submodule.span K {y | ∃ i, push (x i) = y ∧ N.Coprime (m i)} ∧
      ∀ i, P (push (x i)) = if N.Coprime (m i) then push (x i) else 0 := by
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
  refine simultaneous_primitive_projector N hN q pull (fun i => push (x i)) m hs ?_ ?_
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

/-- The old pullback is a complement to the norm kernel in the
linear realization. The formula records both components uniquely. -/
theorem old_primitive_decomposition {W : Type*} [AddCommGroup W] [Module K W]
    (p : ℕ) (hp : 0 < p) (pull : W →ₗ[K] V) (q : V →ₗ[K] W)
    (deg : ∀ w, q (pull w) = (p : K) • w) (v : V) :
    q (screen p pull q v) = 0 ∧
    v = screen p pull q v + pull ((p : K)⁻¹ • q v) ∧
    ∀ u w, q u = 0 → v = u + pull w →
      u = screen p pull q v ∧ w = (p : K)⁻¹ • q v := by
  have nz : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have dec : v = screen p pull q v + pull ((p : K)⁻¹ • q v) := by
    rw [map_smul]
    exact (sub_add_cancel v ((p : K)⁻¹ • pull (q v))).symm
  refine ⟨?_,dec,?_⟩
  · change q (v - (p : K)⁻¹ • pull (q v)) = 0
    rw [map_sub,map_smul,deg,smul_smul,inv_mul_cancel₀ nz,one_smul,sub_self]
  · intro u w hu eq
    have hw : w = (p : K)⁻¹ • q v := by
      rw [eq,map_add,hu,zero_add,deg,smul_smul,inv_mul_cancel₀ nz,one_smul]
    rw [hw] at eq
    exact ⟨add_right_cancel (eq.symm.trans dec),hw⟩

/-- The primitive projector is equivariant for every endomorphism
diagonal on the same spanning family, including the symmetric rotation. -/
theorem projector_commutes_on_labels (N : ℕ) (P D : V →ₗ[K] V)
    (v : I → V) (m : I → ℕ) (a : I → K)
    (span : Submodule.span K (Set.range v) = ⊤)
    (label : ∀ i, P (v i) = if N.Coprime (m i) then v i else 0)
    (act : ∀ i, D (v i) = a i • v i) :
    P.comp D = D.comp P ∧ ∀ y ∈ P.range, D y ∈ P.range := by
  have le : Submodule.span K (Set.range v) ≤ LinearMap.ker (P.comp D - D.comp P) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    change P (D (v i)) = D (P (v i))
    rw [act,map_smul,label]
    split
    · exact (act i).symm
    · rw [smul_zero,map_zero]
  rw [span] at le
  have comm : P.comp D = D.comp P := by
    apply LinearMap.ext
    intro x
    have h := LinearMap.mem_ker.mp (le (show x ∈ (⊤ : Submodule K V) by simp))
    rw [LinearMap.sub_apply] at h
    exact sub_eq_zero.mp h
  refine ⟨comm,?_⟩
  rintro _ ⟨v,rfl⟩
  exact ⟨D v,LinearMap.congr_fun comm v⟩

end
end PaperIIExternal.Prop15
#print axioms PaperIIExternal.Prop15.screen
#print axioms PaperIIExternal.Prop15.filter_projector
#print axioms PaperIIExternal.Prop15.simultaneous_primitive_projector
#print axioms PaperIIExternal.Prop15.prime_power_new_rank
#print axioms PaperIIExternal.Prop15.projector_from_euler
#print axioms PaperIIExternal.Prop15.old_primitive_decomposition
#print axioms PaperIIExternal.Prop15.projector_commutes_on_labels
