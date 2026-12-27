import Mathlib
/- Algebraic descent of the minimal polynomial through a faithful
realization. Application to the geometric endomorphism still requires
that realization and the primitive spanning property. -/
namespace PaperIIExternal.Priority17
noncomputable section
open Polynomial
set_option maxHeartbeats 3000000

section
variable {F X : Type*} [Field F] [AddCommGroup X] [Module F X]
private theorem spanning_annihilator
    (T : Module.End F X) (P : Polynomial F)
    (hspan : Submodule.span F {x : X | ∃ a : F, T x = a • x ∧ P.eval a = 0} = ⊤) :
    Polynomial.aeval T P = 0 := by
  have hk : Submodule.span F {x : X | ∃ a : F, T x = a • x ∧ P.eval a = 0} ≤
      (Polynomial.aeval T P).ker := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨a,ha,hP⟩ := hx
    change Polynomial.aeval T P x = 0
    have hpow (n : ℕ) : (T^n) x = a^n • x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Module.End.mul_apply, ha, map_smul, ih, smul_smul]
        rw [mul_comm a, ← pow_succ]
    have he (Q : Polynomial F) : Polynomial.aeval T Q x = Q.eval a • x := by
      change Q.eval₂ (algebraMap F (Module.End F X)) T x = Q.eval a • x
      induction Q using Polynomial.induction_on' with
      | add R S hR hS =>
        rw [Polynomial.eval₂_add, LinearMap.add_apply, hR, hS,
          Polynomial.eval_add, add_smul]
      | monomial n c =>
        rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial]
        simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply, hpow, smul_smul]
    rw [he, hP, zero_smul]
  rw [hspan] at hk
  apply LinearMap.ext
  intro x
  exact hk (show x ∈ (⊤ : Submodule F X) from trivial)


end

section
variable {F L A : Type*} [Field F] [Field L] [Algebra F L]
  [Ring A] [Nontrivial A] [Algebra F A]
private def actionFromGenerator (s : L) (T : A) (hs : IsIntegral F s)
    (h : Polynomial.aeval T (minpoly F s) = 0) :
    IntermediateField.adjoin F ({s} : Set L) →ₐ[F] A :=
  (show AdjoinRoot (minpoly F s) →ₐ[F] A from
    Ideal.Quotient.liftₐ (Ideal.span ({minpoly F s} : Set (Polynomial F)))
      (Polynomial.aeval T) (by
        intro q hq
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hq
        rw [hr, map_mul, h, zero_mul])).comp
      (IntermediateField.adjoinRootEquivAdjoin F hs).symm.toAlgHom


end

variable {L : Type*} [Field L] [CharZero L] [Normal ℚ L]
variable {N : ℕ} [NeZero N]

theorem symmetric_conjugate (z : L) (hz : IsPrimitiveRoot z N)
    (i : ℕ) (hi : N.Coprime i) :
    aeval (z^i + (z^i)⁻¹) (minpoly ℚ (z + z⁻¹)) = 0 := by
  have irr := cyclotomic.irreducible_rat (NeZero.pos N)
  have he : IsConjRoot ℚ (z^i) z :=
    ((hz.pow_of_coprime i hi.symm).minpoly_eq_cyclotomic_of_irreducible irr).symm.trans
      (hz.minpoly_eq_cyclotomic_of_irreducible irr)
  obtain ⟨σ,hσ⟩ := isConjRoot_iff_exists_algEquiv.mp he
  have hc : IsConjRoot ℚ (z + z⁻¹) (σ (z + z⁻¹)) := isConjRoot_of_algEquiv _ _
  rw [map_add, map_inv₀, hσ] at hc
  exact hc.aeval_eq_zero

theorem rm_on_primitive_realization {V A : Type*} [AddCommGroup V] [Module L V]
    [Ring A] [Nontrivial A] [Algebra ℚ A]
    [Algebra ℚ (Module.End L V)] [IsScalarTower ℚ L (Module.End L V)]
    (ρ : A →ₐ[ℚ] Module.End L V) (faithful : Function.Injective ρ)
    (z : L) (hz : IsPrimitiveRoot z N) (T : A)
    (span : Submodule.span L {v : V | ∃ i : ℕ, N.Coprime i ∧
      ρ T v = (z^i + (z^i)⁻¹) • v} = ⊤) :
    minpoly ℚ T = minpoly ℚ (z + z⁻¹) ∧
      ∃ f : IntermediateField.adjoin ℚ ({z + z⁻¹} : Set L) →ₐ[ℚ] A,
        Function.Injective f ∧ f (IntermediateField.AdjoinSimple.gen ℚ (z + z⁻¹)) = T ∧
        f.range = Algebra.adjoin ℚ ({T} : Set A) := by
  let P := minpoly ℚ (z + z⁻¹)
  have hs : IsIntegral ℚ (z + z⁻¹) :=
    ((hz.isIntegral (NeZero.pos N)).add (hz.inv.isIntegral (NeZero.pos N))).tower_top
  have vanish : aeval T P = 0 := by
    apply faithful
    rw [map_zero, ← aeval_algHom_apply,
      aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ L (Module.End L V)).symm]
    apply spanning_annihilator
    apply top_unique
    rw [← span]
    apply Submodule.span_mono
    rintro v ⟨i,hi,hv⟩
    refine ⟨z^i + (z^i)⁻¹,hv,?_⟩
    rw [← eval₂_eq_eval_map]
    exact symmetric_conjugate z hz i hi
  let f := actionFromGenerator (z + z⁻¹) T hs vanish
  let e := IntermediateField.adjoinRootEquivAdjoin ℚ hs
  have act (p : ℚ[X]) : f (e (AdjoinRoot.mk P p)) = aeval T p := by
    unfold f actionFromGenerator
    rw [AlgHom.comp_apply]
    rw [AlgEquiv.coe_toAlgHom]
    unfold e
    rw [AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨((minpoly.eq_iff_aeval_minpoly_eq_zero hs).2 vanish).symm, f, f.injective, ?_, ?_⟩
  · have he := act X
    rw [AdjoinRoot.mk_X, aeval_X] at he
    unfold e P at he
    rw [IntermediateField.adjoinRootEquivAdjoin_apply_root] at he
    exact he
  · rw [Algebra.adjoin_singleton_eq_range_aeval]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨u,rfl⟩ := e.surjective y
      refine AdjoinRoot.induction_on P u ?_
      intro p
      exact ⟨p,(act p).symm⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,act p⟩

/-- Derive the spanning hypothesis of the RM theorem from Euler
characters and the quotient correspondence. The new image is phrased
as in primitive_from_euler, so no diagonalization on B is assumed. -/
theorem quotient_eigenspan {E V B I : Type*}
    [AddCommGroup E] [Module L E] [AddCommGroup V] [Module L V]
    [AddCommGroup B] [Module L B]
    (z : L) (hz : IsPrimitiveRoot z N)
    (σ : E ≃ₗ[L] E) (ι : E →ₗ[L] E)
    (push : E →ₗ[L] V) (pull : V →ₗ[L] E)
    (inc : B →ₗ[L] V) (hinj : Function.Injective inc) (T : B →ₗ[L] B)
    (x : I → E) (m : I → ℕ)
    (newImage : inc.range = Submodule.span L {v | ∃ i, push (x i) = v ∧ N.Coprime (m i)})
    (eigen : ∀ i, σ (x i) = z^(m i) • x i)
    (transfer : ∀ u, pull (push u) = u + ι u)
    (fixed : ∀ u, push (ι u) = push u)
    (dihedral : ∀ u, σ (ι u) = ι (σ.symm u))
    (restrictT : ∀ b, inc (T b) = push (σ (pull (inc b)))) :
    Submodule.span L {b : B | ∃ i : ℕ, N.Coprime i ∧
      T b = (z^i + (z^i)⁻¹) • b} = ⊤ := by
  let S := Submodule.span L {b : B | ∃ i : ℕ, N.Coprime i ∧ T b = (z^i + (z^i)⁻¹) • b}
  have sub : inc.range ≤ S.map inc := by
    rw [newImage]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl,hi⟩
    have mem : push (x i) ∈ inc.range := by
      rw [newImage]
      exact Submodule.subset_span ⟨i,rfl,hi⟩
    obtain ⟨b,hb⟩ := mem
    refine ⟨b,Submodule.subset_span ⟨m i,hi,?_⟩,hb⟩
    have nz : z ≠ 0 := by
      intro h
      have e := hz.pow_eq_one
      rw [h, zero_pow (NeZero.ne N)] at e
      exact zero_ne_one e
    have inv : σ.symm (x i) = (z^(m i))⁻¹ • x i := by
      apply σ.injective
      rw [LinearEquiv.apply_symm_apply, map_smul, eigen, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero _ nz), one_smul]
    apply hinj
    rw [restrictT, map_smul, hb, transfer, map_add, dihedral, map_add, fixed,
      eigen, inv, map_smul, map_smul, add_smul]
  apply top_unique
  intro b _
  obtain ⟨a,ha,e⟩ := sub (show inc b ∈ inc.range from ⟨b,rfl⟩)
  have hab : a = b := hinj e
  subst a
  exact ha

/-- Restrict the actual linear correspondence push ∘ σ ∘ pull to
the span of primitive images and derive its symmetric eigencharacters.
No restricted operator or intertwining identity is an input. -/
theorem primitive_correspondence {E V I : Type*}
    [AddCommGroup E] [Module L E] [AddCommGroup V] [Module L V]
    (z : L) (hz : IsPrimitiveRoot z N)
    (σ : E ≃ₗ[L] E) (ι : E →ₗ[L] E)
    (push : E →ₗ[L] V) (pull : V →ₗ[L] E)
    (x : I → E) (m : I → ℕ)
    (eigen : ∀ i, σ (x i) = z^(m i) • x i)
    (transfer : ∀ u, pull (push u) = u + ι u)
    (fixed : ∀ u, push (ι u) = push u)
    (dihedral : ∀ u, σ (ι u) = ι (σ.symm u)) :
    let S := Submodule.span L {v | ∃ i, push (x i) = v ∧ N.Coprime (m i)}
    ∃ T : S →ₗ[L] S, (∀ b : S, (T b : V) = push (σ (pull (b : V)))) ∧
      Submodule.span L {b : S | ∃ i : ℕ, N.Coprime i ∧
        T b = (z^i + (z^i)⁻¹) • b} = ⊤ := by
  intro S
  let D := push.comp (σ.toLinearMap.comp pull)
  have stable : S ≤ S.comap D := by
    unfold S
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl,hi⟩
    change push (σ (pull (push (x i)))) ∈ S
    have nz : z ≠ 0 := by
      intro h
      have e := hz.pow_eq_one
      rw [h, zero_pow (NeZero.ne N)] at e
      exact zero_ne_one e
    have inv : σ.symm (x i) = (z^(m i))⁻¹ • x i := by
      apply σ.injective
      rw [LinearEquiv.apply_symm_apply, map_smul, eigen, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero _ nz), one_smul]
    rw [transfer,map_add,dihedral,map_add,fixed,eigen,inv,map_smul,map_smul,← add_smul]
    exact S.smul_mem _ (Submodule.subset_span ⟨i,rfl,hi⟩)
  let T : S →ₗ[L] S := D.restrict (fun _ h => stable h)
  refine ⟨T,fun _ => rfl,?_⟩
  exact quotient_eigenspan z hz σ ι push pull S.subtype (fun _ _ h => Subtype.ext h)
    T x m (Submodule.range_subtype S) eigen transfer fixed dihedral (fun _ => rfl)

theorem rm_from_quotient_maps {E V B I A : Type*} [Ring A] [Nontrivial A] [Algebra ℚ A]
    [AddCommGroup E] [Module L E] [AddCommGroup V] [Module L V]
    [AddCommGroup B] [Module L B]
    [Algebra ℚ (Module.End L B)] [IsScalarTower ℚ L (Module.End L B)]
    (ρ : A →ₐ[ℚ] Module.End L B) (faithful : Function.Injective ρ)
    (z : L) (hz : IsPrimitiveRoot z N)
    (σ : E ≃ₗ[L] E) (ι : E →ₗ[L] E)
    (push : E →ₗ[L] V) (pull : V →ₗ[L] E)
    (inc : B →ₗ[L] V) (hinj : Function.Injective inc) (T : A)
    (x : I → E) (m : I → ℕ)
    (newImage : inc.range = Submodule.span L {v | ∃ i, push (x i) = v ∧ N.Coprime (m i)})
    (eigen : ∀ i, σ (x i) = z^(m i) • x i)
    (transfer : ∀ u, pull (push u) = u + ι u)
    (fixed : ∀ u, push (ι u) = push u)
    (dihedral : ∀ u, σ (ι u) = ι (σ.symm u))
    (restrictT : ∀ b, inc (ρ T b) = push (σ (pull (inc b)))) :
    minpoly ℚ T = minpoly ℚ (z + z⁻¹) ∧
      ∃ f : IntermediateField.adjoin ℚ ({z + z⁻¹} : Set L) →ₐ[ℚ] A,
        Function.Injective f ∧ f (IntermediateField.AdjoinSimple.gen ℚ (z + z⁻¹)) = T ∧
        f.range = Algebra.adjoin ℚ ({T} : Set A) := by
  exact rm_on_primitive_realization ρ faithful z hz T
    (quotient_eigenspan z hz σ ι push pull inc hinj (ρ T) x m newImage eigen
      transfer fixed dihedral restrictT)

/-- On the Euler realization the two transfer identities already
imply invariance of pushforward under the involution. -/
theorem fixed_push_from_transfer {E V : Type*}
    [AddCommGroup E] [Module L E] [AddCommGroup V] [Module L V]
    (push : E →ₗ[L] V) (pull : V →ₗ[L] E) (ι : E →ₗ[L] E)
    (degree : ∀ v, push (pull v) = (2 : L) • v)
    (transfer : ∀ u, pull (push u) = u + ι u) :
    ∀ u, push (ι u) = push u := by
  intro u
  have h := degree (push u)
  rw [transfer,map_add,two_smul] at h
  exact add_left_cancel h

/-- For each Galois operator it suffices to fix the symmetric
correspondence. The whole realized real multiplication field is then
fixed pointwise. The range condition is supplied by rm_from_quotient_maps. -/
theorem rm_fixed_of_generator {A : Type*} [Ring A] [Algebra ℚ A]
    (z : L) (T : A)
    (f : IntermediateField.adjoin ℚ ({z + z⁻¹} : Set L) →ₐ[ℚ] A)
    (image : f.range = Algebra.adjoin ℚ ({T} : Set A))
    (g : A →ₐ[ℚ] A) (fixT : g T = T) : ∀ x, g (f x) = f x := by
  have h : Set.EqOn g (AlgHom.id ℚ A) ({T} : Set A) := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact fixT
  intro x
  have mem : f x ∈ Algebra.adjoin ℚ ({T} : Set A) := by
    rw [← image]
    exact ⟨x,rfl⟩
  exact AlgHom.adjoin_le_equalizer g (AlgHom.id ℚ A) h mem

end
end PaperIIExternal.Priority17
#print axioms PaperIIExternal.Priority17.symmetric_conjugate
#print axioms PaperIIExternal.Priority17.rm_on_primitive_realization
#print axioms PaperIIExternal.Priority17.quotient_eigenspan
#print axioms PaperIIExternal.Priority17.primitive_correspondence
#print axioms PaperIIExternal.Priority17.rm_from_quotient_maps
#print axioms PaperIIExternal.Priority17.fixed_push_from_transfer
#print axioms PaperIIExternal.Priority17.rm_fixed_of_generator
