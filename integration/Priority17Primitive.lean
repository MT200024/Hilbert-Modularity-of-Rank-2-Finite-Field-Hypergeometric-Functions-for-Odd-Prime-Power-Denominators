import Priority16
import Priority17

namespace PaperIIExternal.Priority17
noncomputable section
open Finset PaperIIExternal.Prop15
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
variable {L : Type*} [Field L] [CharZero L] [Normal ℚ L]
variable {N : ℕ} [NeZero N]
variable {E V : Type*} [AddCommGroup E] [Module L E] [AddCommGroup V] [Module L V]
variable {W F : ℕ → Type*} [∀ p, AddCommGroup (W p)] [∀ p, Module L (W p)]
  [∀ p, AddCommGroup (F p)] [∀ p, Module L (F p)]

/-- Fourier averaging supplies a labelled spanning family upstairs.
This construction also works when some character spaces vanish. -/
theorem cyclic_fourier_family (z : L) (hz : IsPrimitiveRoot z N)
    (s : Module.End L E) (hs : s^N = 1) :
    ∃ x : Fin N × E → E, Submodule.span L (Set.range x) = ⊤ ∧
      ∀ i, s (x i) = z^i.1.val • x i := by
  have hn := NeZero.pos N
  let d := fun k : ℕ => (z^k)⁻¹ • s
  let A := fun k : ℕ => ∑ i ∈ range N, (d k)^i
  have nz : z ≠ 0 := by
    intro e
    have h := hz.pow_eq_one
    rw [e,zero_pow hn.ne'] at h
    exact zero_ne_one h
  let x : Fin N × E → E := fun i => A i.1.val i.2
  refine ⟨x, ?_, ?_⟩
  · have ortho (i : ℕ) (hi : i ∈ range N) :
        (∑ k ∈ range N, (d k)^i) = if i = 0 then (N : L) • (1 : Module.End L E) else 0 := by
      by_cases h : i = 0
      · rw [if_pos h,h]
        simp only [pow_zero,sum_const,card_range,Nat.cast_smul_eq_nsmul]
      have nd : ¬ N ∣ i := fun hd =>
        (not_le_of_gt (mem_range.mp hi)) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
      have term (k : ℕ) (_ : k ∈ range N) :
          (d k)^i = ((z⁻¹)^i)^k • s^i := by
        unfold d
        rw [smul_pow,inv_pow,inv_pow,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm]
      rw [sum_congr rfl term,← sum_smul,character_sum hz.inv i,if_neg nd,zero_smul,if_neg h]
    have total : (∑ k ∈ range N, A k) = (N : L) • (1 : Module.End L E) := by
      unfold A
      rw [sum_comm,sum_congr rfl ortho,sum_ite_eq',if_pos (mem_range.mpr hn)]
    let S := Submodule.span L (Set.range x)
    apply top_unique
    intro y _
    have hy : (∑ k ∈ range N, A k) y ∈ S := by
      rw [LinearMap.sum_apply]
      apply S.sum_mem
      intro k hk
      exact Submodule.subset_span (show A k y ∈ Set.range x from
        ⟨(⟨k,mem_range.mp hk⟩,y),rfl⟩)
    rw [total,LinearMap.smul_apply,Module.End.one_apply] at hy
    have n0 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simpa only [smul_smul,inv_mul_cancel₀ n0,one_smul] using S.smul_mem (N : L)⁻¹ hy
  · rintro ⟨⟨k,hk⟩,y⟩
    change s (A k y) = z^k • A k y
    have per : (d k)^N = 1 := by
      unfold d
      rw [smul_pow,inv_pow,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,
        one_pow,inv_one,one_smul,hs]
    have fixA : (d k - 1) * A k = 0 := by
      unfold A
      rw [mul_geom_sum,per,sub_self]
    have e := LinearMap.congr_fun fixA y
    change (z^k)⁻¹ • s (A k y) - A k y = 0 at e
    have he := congrArg (fun u : E => z^k • u) (sub_eq_zero.mp e)
    rwa [smul_smul,mul_inv_cancel₀ (pow_ne_zero k nz),one_smul] at he

/-- Data needed at each prime step of the simultaneous primitive
projector. The deck maps are powers of the upper-level rotation.
No eigenvectors, primitive spans or projected operators occur here. -/
def compatible_cyclic_steps (N : ℕ)
    (s : Module.End L E) (ι : E →ₗ[L] E) (push : E →ₗ[L] V) (pull : V →ₗ[L] E)
    (q : ∀ p, V →ₗ[L] W p) (r : ∀ p, W p →ₗ[L] V)
    (pushOld : ∀ p, F p →ₗ[L] W p) (pullOld : ∀ p, W p →ₗ[L] F p)
    (up : ∀ p, F p →ₗ[L] E) (down : ∀ p, E →ₗ[L] F p) (t : ∀ p, F p →ₗ[L] F p) : Prop :=
  ∀ p, Nat.Prime p → p ∣ N →
    (∀ w, q p (r p w) = (p : L) • w) ∧
    (∀ w, pull (r p w) = up p (pullOld p w)) ∧
    (∀ y, q p (push y) = pushOld p (down p y)) ∧
    (∀ y, up p (t p y) = ι (up p y)) ∧
    (∀ y, pullOld p (pushOld p y) = y + t p y) ∧
    (∀ y, up p (down p y) = ∑ j ∈ range p, (s ^ ((N/p)*j)) y)

/-- The primitive norm kernel has a projector with the correct
eigenspan, obtained from the degree and geometric transfer laws alone.
The root and labels at each lower step are computed from the rotation. -/
theorem cyclic_kernel_projector
    (z : L) (hz : IsPrimitiveRoot z N)
    (σ : E ≃ₗ[L] E) (ι : E →ₗ[L] E)
    (push : E →ₗ[L] V) (pull : V →ₗ[L] E)
    (q : ∀ p, V →ₗ[L] W p) (r : ∀ p, W p →ₗ[L] V)
    (pushOld : ∀ p, F p →ₗ[L] W p) (pullOld : ∀ p, W p →ₗ[L] F p)
    (up : ∀ p, F p →ₗ[L] E) (down : ∀ p, E →ₗ[L] F p) (t : ∀ p, F p →ₗ[L] F p)
    (period : (σ.toLinearMap : Module.End L E)^N = 1)
    (degree : ∀ v, push (pull v) = (2 : L) • v)
    (transfer : ∀ u, pull (push u) = u + ι u)
    (steps : compatible_cyclic_steps N σ.toLinearMap ι push pull q r pushOld pullOld up down t) :
    ∃ (x : Fin N × E → E) (P : V →ₗ[L] V),
      (∀ i, σ (x i) = z^i.1.val • x i) ∧ P.comp P = P ∧
      P.range = primitiveSpace N q ∧
      P.range = Submodule.span L {v | ∃ i, push (x i) = v ∧ N.Coprime i.1.val} ∧
      ∀ i, P (push (x i)) = if N.Coprime i.1.val then push (x i) else 0 := by
  let s : Module.End L E := σ.toLinearMap
  obtain ⟨x,span,eigen⟩ := cyclic_fourier_family z hz s period
  have powers (i : Fin N × E) (a : ℕ) : (s^a) (x i) = (z^i.1.val)^a • x i := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, Module.End.mul_apply, eigen, map_smul, ih, smul_smul,
        pow_succ, mul_comm (z^i.1.val)]
  let deck : ℕ → ℕ → E →ₗ[L] E := fun p j => s ^ ((N/p)*j)
  let root : ℕ → L := fun p => z^(N/p)
  have lab (p : ℕ) (i : Fin N × E) (j : ℕ) :
      deck p j (x i) = ((root p)^i.1.val)^j • x i := by
    unfold deck root
    rw [powers, pow_mul (z^i.1.val) (N/p) j, ← pow_mul z i.1.val (N/p),
      ← pow_mul z (N/p) i.1.val, Nat.mul_comm i.1.val (N/p)]
  have primeRoot (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ N) :
      IsPrimitiveRoot (root p) p :=
    IsPrimitiveRoot.pow (NeZero.pos N) hz (Nat.div_mul_cancel hd).symm
  obtain ⟨P,hP,rangeP,imageP,acts⟩ :=
    projector_from_euler N (NeZero.ne N) push pull pushOld pullOld up down r q ι t deck root
      x (fun i => i.1.val) span degree transfer (by
        intro p hp hd
        obtain ⟨a,b,c,d,e,f⟩ := steps p hp hd
        exact ⟨primeRoot p hp hd,a,b,c,d,e,f,lab p⟩)
  exact ⟨x,P,eigen,hP,rangeP,imageP,acts⟩

/-- The rotation correspondence restricts to the simultaneous norm
kernel for arbitrary levels. No rank, eigenbasis or stability assumption
is made on the quotient or its kernel. -/
theorem cyclic_kernel_rotation
    (z : L) (hz : IsPrimitiveRoot z N)
    (σ : E ≃ₗ[L] E) (ι : E →ₗ[L] E)
    (push : E →ₗ[L] V) (pull : V →ₗ[L] E)
    (q : ∀ p, V →ₗ[L] W p) (r : ∀ p, W p →ₗ[L] V)
    (pushOld : ∀ p, F p →ₗ[L] W p) (pullOld : ∀ p, W p →ₗ[L] F p)
    (up : ∀ p, F p →ₗ[L] E) (down : ∀ p, E →ₗ[L] F p) (t : ∀ p, F p →ₗ[L] F p)
    (period : (σ.toLinearMap : Module.End L E)^N = 1)
    (degree : ∀ v, push (pull v) = (2 : L) • v)
    (transfer : ∀ u, pull (push u) = u + ι u)
    (steps : compatible_cyclic_steps N σ.toLinearMap ι push pull q r pushOld pullOld up down t)
    (dihedral : ∀ u, σ (ι u) = ι (σ.symm u)) :
    let S := primitiveSpace N q
    ∃ T : S →ₗ[L] S, (∀ b : S, (T b : V) = push (σ (pull (b : V)))) ∧
      Submodule.span L {b : S | ∃ i : ℕ, N.Coprime i ∧
        T b = (z^i + (z^i)⁻¹) • b} = ⊤ := by
  obtain ⟨x,P,eigen,_,hP,span,_⟩ := cyclic_kernel_projector z hz σ ι push pull q r
    pushOld pullOld up down t period degree transfer steps
  have eq := hP.symm.trans span
  rw [eq]
  exact primitive_correspondence z hz σ ι push pull x (fun i => i.1.val)
    eigen transfer (fixed_push_from_transfer push pull ι degree transfer) dihedral

/-- Real multiplication on the linear primitive kernel, with the
operator itself constructed from the global rotation and the quotient.
This assertion concerns the realization. Endomorphisms of an abelian
variety require the geometric comparison below. -/
theorem rm_on_cyclic_kernel
    (z : L) (hz : IsPrimitiveRoot z N)
    (σ : E ≃ₗ[L] E) (ι : E →ₗ[L] E)
    (push : E →ₗ[L] V) (pull : V →ₗ[L] E)
    (q : ∀ p, V →ₗ[L] W p) (r : ∀ p, W p →ₗ[L] V)
    (pushOld : ∀ p, F p →ₗ[L] W p) (pullOld : ∀ p, W p →ₗ[L] F p)
    (up : ∀ p, F p →ₗ[L] E) (down : ∀ p, E →ₗ[L] F p) (t : ∀ p, F p →ₗ[L] F p)
    (period : (σ.toLinearMap : Module.End L E)^N = 1)
    (degree : ∀ v, push (pull v) = (2 : L) • v)
    (transfer : ∀ u, pull (push u) = u + ι u)
    (steps : compatible_cyclic_steps N σ.toLinearMap ι push pull q r pushOld pullOld up down t)
    (dihedral : ∀ u, σ (ι u) = ι (σ.symm u))
    [Nontrivial (Module.End L ↥(primitiveSpace N q))]
    [Algebra ℚ (Module.End L ↥(primitiveSpace N q))]
    [IsScalarTower ℚ L (Module.End L ↥(primitiveSpace N q))] :
    ∃ T : Module.End L ↥(primitiveSpace N q),
      (∀ b : ↥(primitiveSpace N q), (T b : V) = push (σ (pull (b : V)))) ∧
      minpoly ℚ T = minpoly ℚ (z + z⁻¹) ∧
      ∃ f : IntermediateField.adjoin ℚ ({z + z⁻¹} : Set L) →ₐ[ℚ]
          Module.End L ↥(primitiveSpace N q),
        Function.Injective f ∧ f (IntermediateField.AdjoinSimple.gen ℚ (z + z⁻¹)) = T ∧
        f.range = Algebra.adjoin ℚ ({T} : Set (Module.End L ↥(primitiveSpace N q))) := by
  obtain ⟨T,restriction,span⟩ := cyclic_kernel_rotation z hz σ ι push pull q r
    pushOld pullOld up down t period degree transfer steps dihedral
  refine ⟨T,restriction,?_⟩
  exact rm_on_primitive_realization (AlgHom.id ℚ (Module.End L ↥(primitiveSpace N q)))
    (fun _ _ h => h) z hz T span

/-- At a prime power, factorization of the cleared projector through
the inclusion and annihilation by the old norm already identify its
range. A surjectivity assertion on the factor map is unnecessary. -/
theorem primitive_range_of_cleared_factorization {B : Type*}
    [AddCommGroup B] [Module L B] {p : ℕ} (a : ℕ) (hp : p.Prime) (hN : N = p^(a+1))
    (q : ∀ j, V →ₗ[L] W j) (r : W p →ₗ[L] V)
    (degree : ∀ w, q p (r w) = (p : L) • w)
    (inc : B →ₗ[L] V) (π : V →ₗ[L] B)
    (factor : inc.comp π = newOperator p r (q p))
    (annihilate : ∀ b, q p (inc b) = 0) :
    inc.range = primitiveSpace N q := by
  have hd : p ∣ N := by rw [hN,pow_succ]; exact dvd_mul_left _ _
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    apply (mem_primitiveSpace N q (inc b)).mpr
    intro j hj hdiv
    rw [hN] at hdiv
    have he := (Nat.prime_dvd_prime_iff_eq hj hp).mp (hj.dvd_of_dvd_pow hdiv)
    subst j
    exact annihilate b
  · intro v hv
    have h : v ∈ (q p).ker :=
      LinearMap.mem_ker.mpr ((mem_primitiveSpace N q v).mp hv p hp hd)
    rw [← new_range_eq_kernel hp.pos r (q p) degree, ← factor] at h
    obtain ⟨w,hw⟩ := h
    exact ⟨π w,hw⟩

/-- Combination for odd prime powers. A faithful realization carrying
the two cleared-projector identities suffices in place of a prescribed
primitive character image. Neither the Euler eigenspans nor the
real-cyclotomic minimal polynomial nor a fixed generator are assumed.
Conjugation laws and the geometric restriction of the correspondence
to the factor are still required. -/
theorem prime_power_rm_from_cleared_factor {A B Γ : Type*}
    [Ring A] [Nontrivial A] [Algebra ℚ A]
    [AddCommGroup B] [Module L B]
    [Algebra ℚ (Module.End L B)] [IsScalarTower ℚ L (Module.End L B)]
    (ρ : A →ₐ[ℚ] Module.End L B) (faithful : Function.Injective ρ)
    {p : ℕ} (a : ℕ) (hp : p.Prime) (hN : N = p^(a+1))
    (z : L) (hz : IsPrimitiveRoot z N)
    (σ : E ≃ₗ[L] E) (ι : E →ₗ[L] E)
    (push : E →ₗ[L] V) (pull : V →ₗ[L] E)
    (q : ∀ p, V →ₗ[L] W p) (r : ∀ p, W p →ₗ[L] V)
    (pushOld : ∀ p, F p →ₗ[L] W p) (pullOld : ∀ p, W p →ₗ[L] F p)
    (up : ∀ p, F p →ₗ[L] E) (down : ∀ p, E →ₗ[L] F p) (t : ∀ p, F p →ₗ[L] F p)
    (period : (σ.toLinearMap : Module.End L E)^N = 1)
    (degree : ∀ v, push (pull v) = (2 : L) • v)
    (transfer : ∀ u, pull (push u) = u + ι u)
    (steps : compatible_cyclic_steps N σ.toLinearMap ι push pull q r pushOld pullOld up down t)
    (dihedral : ∀ u, σ (ι u) = ι (σ.symm u))
    (inc : B →ₗ[L] V) (hinj : Function.Injective inc) (π : V →ₗ[L] B)
    (factor : inc.comp π = newOperator p (r p) (q p))
    (annihilate : ∀ b, q p (inc b) = 0)
    (T : A) (restrictT : ∀ b, inc (ρ T b) = push (σ (pull (inc b))))
    (act : Γ → A →ₐ[ℚ] A) (τ : Γ → Equiv.Perm B) (c : Γ → E →+ E)
    (conj : ∀ γ u b, ρ (act γ u) (τ γ b) = τ γ (ρ u b))
    (compat : ∀ γ b, c γ (pull (inc b)) = pull (inc (τ γ b)))
    (rot : ∀ γ, (∀ u, c γ (σ u) = σ (c γ u)) ∨
      (∀ u, c γ (σ u) = σ.symm (c γ u))) :
    let D : Subalgebra ℚ A := ⨅ γ : Γ, AlgHom.equalizer (act γ) (AlgHom.id ℚ A)
    minpoly ℚ T = minpoly ℚ (z + z⁻¹) ∧
      ∃ f : IntermediateField.adjoin ℚ ({z + z⁻¹} : Set L) →ₐ[ℚ] D,
        Function.Injective f ∧
        (f (IntermediateField.AdjoinSimple.gen ℚ (z + z⁻¹)) : A) = T ∧
        (D.val.comp f).range = Algebra.adjoin ℚ ({T} : Set A) := by
  have hd : p ∣ N := by rw [hN,pow_succ]; exact dvd_mul_left _ _
  have eq := primitive_range_of_cleared_factorization a hp hN q (r p)
    (steps p hp hd).1 inc π factor annihilate
  obtain ⟨x,P,eigen,_,hP,span,_⟩ := cyclic_kernel_projector z hz σ ι push pull q r
    pushOld pullOld up down t period degree transfer steps
  exact rm_into_fixed_subalgebra ρ faithful z hz σ ι push pull inc hinj T x
    (fun i => i.1.val) (eq.trans (hP.symm.trans span)) eigen degree transfer dihedral
    restrictT act τ c conj compat rot

end
end PaperIIExternal.Priority17

#print axioms PaperIIExternal.Priority17.cyclic_fourier_family
#print axioms PaperIIExternal.Priority17.compatible_cyclic_steps
#print axioms PaperIIExternal.Priority17.cyclic_kernel_projector
#print axioms PaperIIExternal.Priority17.cyclic_kernel_rotation
#print axioms PaperIIExternal.Priority17.rm_on_cyclic_kernel
#print axioms PaperIIExternal.Priority17.primitive_range_of_cleared_factorization
#print axioms PaperIIExternal.Priority17.prime_power_rm_from_cleared_factor

