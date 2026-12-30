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

/-- On the pullback of the quotient, the correspondence defined by a
single rotation induces the sum of that rotation and its inverse.
The two transfer identities supply invariance of the pullback. -/
theorem pull_rotation_sum {E V : Type*}
    [AddCommGroup E] [Module L E] [AddCommGroup V] [Module L V]
    (σ : E ≃ₗ[L] E) (ι : E →ₗ[L] E)
    (push : E →ₗ[L] V) (pull : V →ₗ[L] E)
    (degree : ∀ v, push (pull v) = (2 : L) • v)
    (transfer : ∀ u, pull (push u) = u + ι u)
    (dihedral : ∀ u, σ (ι u) = ι (σ.symm u)) (v : V) :
    pull (push (σ (pull v))) = σ (pull v) + σ.symm (pull v) := by
  have fixed : ι (pull v) = pull v := by
    have h := transfer (pull v)
    rw [degree, map_smul, two_smul] at h
    exact (add_left_cancel h).symm
  have swap : ι (σ (pull v)) = σ.symm (pull v) := by
    apply σ.injective
    rw [dihedral, LinearEquiv.symm_apply_apply, fixed, LinearEquiv.apply_symm_apply]
  rw [transfer, swap]

/-- Additivity suffices, so this applies to semilinear conjugation as
well as linear actions. Both possible actions on the generator of the
deck group give the same action on the sum. -/
theorem symmetric_rotation_equivariant {E : Type*} [AddCommGroup E] [Module L E]
    (σ : E ≃ₗ[L] E) (c : E →+ E)
    (rot : (∀ u, c (σ u) = σ (c u)) ∨ (∀ u, c (σ u) = σ.symm (c u)))
    (u : E) :
    c (σ u + σ.symm u) = σ (c u) + σ.symm (c u) := by
  rw [map_add]
  rcases rot with h | h
  · have t := h (σ.symm u)
    rw [LinearEquiv.apply_symm_apply] at t
    have inv : c (σ.symm u) = σ.symm (c u) := by
      apply σ.injective
      rw [LinearEquiv.apply_symm_apply]
      exact t.symm
    rw [h u, inv]
  · have t := h (σ.symm u)
    rw [LinearEquiv.apply_symm_apply] at t
    have inv : c (σ.symm u) = σ (c u) := by
      apply σ.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact t.symm
    rw [h u, inv, add_comm]

/-- Descend the whole real field to the simultaneous fixed subalgebra.
The action on the Euler space may invert the rotation. Neither a fixed
generator nor a fixed field embedding is assumed. The geometric inputs
are the transfer maps, primitive realization and conjugation laws.
Identification of the fixed algebra with endomorphisms over the base
requires geometric descent separately. -/
theorem rm_into_fixed_subalgebra {E V B I A Γ : Type*}
    [Ring A] [Nontrivial A] [Algebra ℚ A]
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
    (degree : ∀ v, push (pull v) = (2 : L) • v)
    (transfer : ∀ u, pull (push u) = u + ι u)
    (dihedral : ∀ u, σ (ι u) = ι (σ.symm u))
    (restrictT : ∀ b, inc (ρ T b) = push (σ (pull (inc b))))
    (act : Γ → A →ₐ[ℚ] A) (τ : Γ → Equiv.Perm B) (c : Γ → E →+ E)
    (conj : ∀ γ a b, ρ (act γ a) (τ γ b) = τ γ (ρ a b))
    (compat : ∀ γ b, c γ (pull (inc b)) = pull (inc (τ γ b)))
    (rot : ∀ γ, (∀ u, c γ (σ u) = σ (c γ u)) ∨
      (∀ u, c γ (σ u) = σ.symm (c γ u))) :
    let F : Subalgebra ℚ A := ⨅ γ : Γ, AlgHom.equalizer (act γ) (AlgHom.id ℚ A)
    minpoly ℚ T = minpoly ℚ (z + z⁻¹) ∧
      ∃ f : IntermediateField.adjoin ℚ ({z + z⁻¹} : Set L) →ₐ[ℚ] F,
        Function.Injective f ∧
        (f (IntermediateField.AdjoinSimple.gen ℚ (z + z⁻¹)) : A) = T ∧
        (F.val.comp f).range = Algebra.adjoin ℚ ({T} : Set A) := by
  intro F
  have hpull : Function.Injective pull := by
    intro v w h
    have he := congrArg push h
    rw [degree, degree] at he
    have hc := congrArg (fun y : V => (2 : L)⁻¹ • y) he
    simpa only [smul_smul, inv_mul_cancel₀ (show (2 : L) ≠ 0 by norm_num), one_smul] using hc
  have sum (b : B) :
      pull (inc (ρ T b)) = σ (pull (inc b)) + σ.symm (pull (inc b)) := by
    rw [restrictT]
    exact pull_rotation_sum σ ι push pull degree transfer dihedral (inc b)
  have fixedT (γ : Γ) : act γ T = T := by
    apply faithful
    apply LinearMap.ext
    intro b
    obtain ⟨a,rfl⟩ := (τ γ).surjective b
    rw [conj γ T a]
    apply hinj
    apply hpull
    rw [← compat γ (ρ T a), sum a, symmetric_rotation_equivariant σ (c γ) (rot γ),
      compat γ a, sum (τ γ a)]
  have fixed := fixed_push_from_transfer push pull ι degree transfer
  obtain ⟨hm, f, hf, gen, image⟩ := rm_from_quotient_maps ρ faithful z hz σ ι push pull
    inc hinj T x m newImage eigen transfer fixed dihedral restrictT
  have le : f.range ≤ F := by
    unfold F
    refine le_iInf ?_
    intro γ y hy
    obtain ⟨x, rfl⟩ := hy
    exact rm_fixed_of_generator z T f image (act γ) (fixedT γ) x
  have mem (y : IntermediateField.adjoin ℚ ({z + z⁻¹} : Set L)) : f y ∈ F :=
    le (show f y ∈ f.range from ⟨y, rfl⟩)
  refine ⟨hm, f.codRestrict F mem, (AlgHom.injective_codRestrict f F mem).mpr hf, ?_, ?_⟩
  · exact gen
  · rw [AlgHom.val_comp_codRestrict]
    exact image


/-- Local quadratic determinant norm, valid even at ramified fibres and
over nonreduced base rings. The basis and quadratic relation are inputs;
the norm equality is deduced from the multiplication matrix. The
geometric application must construct these bases and identify j with
the actual quotient involution. -/
theorem quadratic_basis_norm
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (b : Module.Basis (Fin 2) R S) (h0 : b 0 = 1)
    (s t : R) (hmul : b 1 * b 1 = algebraMap R S s * b 1 - algebraMap R S t)
    (j : S ≃ₐ[R] S) (hj : j (b 1) = algebraMap R S s - b 1)
    (x : S) :
    algebraMap R S (Algebra.norm R x) = x * j x := by
  classical
  let a : R := b.repr x 0
  let c : R := b.repr x 1
  have hx : x = a • b 0 + c • b 1 := by
    apply b.repr.injective
    ext i
    fin_cases i <;> simp [a, c, Finsupp.smul_apply]
  have hx' : x = algebraMap R S a + algebraMap R S c * b 1 := by
    simpa only [h0, Algebra.smul_def, mul_one] using hx
  have hc0 : x * b 0 = a • b 0 + c • b 1 := by
    calc
      x * b 0 = x := by rw [h0, mul_one]
      _ = _ := hx
  have hc1 : x * b 1 = (-(c*t)) • b 0 + (a+c*s) • b 1 := by
    calc
      x * b 1 = algebraMap R S a * b 1 + algebraMap R S c * (b 1 * b 1) := by
        rw [hx']
        ring
      _ = _ := by
        rw [hmul, h0]
        simp only [Algebra.smul_def, map_add, map_mul, map_neg, mul_one]
        ring
  have e00 : Algebra.leftMulMatrix b x 0 0 = a := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hc0]
    simp [Finsupp.smul_apply]
  have e10 : Algebra.leftMulMatrix b x 1 0 = c := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hc0]
    simp [Finsupp.smul_apply]
  have e01 : Algebra.leftMulMatrix b x 0 1 = -(c*t) := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hc1]
    simp [Finsupp.smul_apply]
  have e11 : Algebra.leftMulMatrix b x 1 1 = a+c*s := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hc1]
    simp [Finsupp.smul_apply]
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two, e00, e10, e01, e11, hx']
  simp only [map_sub, map_add, map_mul, map_neg, AlgEquiv.commutes, hj]
  linear_combination (algebraMap R S c)^2 * hmul


/-- The quadratic trace and constant coefficient follow from the
involution and its fixed scalar ring; neither the quadratic relation
nor the formula for conjugation on the basis is an input. -/
theorem quadratic_basis_norm_of_invariant_scalars
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (b : Module.Basis (Fin 2) R S) (h0 : b 0 = 1)
    (j : S ≃ₐ[R] S) (hj2 : ∀ x : S, j (j x) = x)
    (fixed : ∀ y : S, j y = y → ∃ r : R, algebraMap R S r = y)
    (x : S) :
    algebraMap R S (Algebra.norm R x) = x * j x := by
  obtain ⟨s, hs⟩ := fixed (b 1 + j (b 1)) (by
    simp only [map_add, hj2]
    exact add_comm _ _)
  obtain ⟨t, ht⟩ := fixed (b 1 * j (b 1)) (by
    simp only [map_mul, hj2]
    exact mul_comm _ _)
  have hj : j (b 1) = algebraMap R S s - b 1 := by
    rw [hs]
    ring
  have hmul : b 1 * b 1 = algebraMap R S s * b 1 - algebraMap R S t := by
    rw [hs, ht]
    ring
  exact quadratic_basis_norm b h0 s t hmul j hj x

/-- Normality carries a generic fixed-field calculation to an integral
affine algebra. This discharges the fixed-scalar hypothesis of the
quadratic norm lemma without assuming a quadratic presentation. The
geometric application still has to supply the actual section rings,
their generic embeddings and a local basis containing one. -/
theorem quadratic_basis_norm_of_normal_generic_fixed
    {R S F E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field E] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    (f : S →ₐ[R] E) (hf : Function.Injective f)
    (b : Module.Basis (Fin 2) R S) (h0 : b 0 = 1)
    (j : S ≃ₐ[R] S) (hj2 : ∀ x : S, j (j x) = x)
    (genericFixed : ∀ x : S, j x = x → ∃ y : F, algebraMap F E y = f x)
    (x : S) :
    algebraMap R S (Algebra.norm R x) = x * j x := by
  apply quadratic_basis_norm_of_invariant_scalars b h0 j hj2 _ x
  intro u hu
  obtain ⟨y, hy⟩ := genericFixed u hu
  have huI : IsIntegral R u := Algebra.IsIntegral.isIntegral u
  have hfI : IsIntegral R (f u) := huI.map f
  have hyI : IsIntegral R y := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom R F E)
      (IsScalarTower.toAlgHom R F E).injective).mp
    change IsIntegral R (algebraMap F E y)
    rw [hy]
    exact hfI
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hyI
  refine ⟨r, hf ?_⟩
  rw [f.commutes, IsScalarTower.algebraMap_apply R F E, hr, hy]


/-- Quadratic norm from an arbitrary two-element basis over a domain.
The characteristic equation is derived directly from the multiplication
matrix, with no special basis or assumed trace formula. The domain
hypothesis is intentional: arbitrary nonreduced base change is a
separate polynomial-identity obligation. -/
theorem quadratic_norm_of_invariant_scalars
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    (b : Module.Basis (Fin 2) R S) (j : S ≃ₐ[R] S)
    (fixed : ∀ y : S, j y = y → ∃ r : R, algebraMap R S r = y)
    (x : S) :
    algebraMap R S (Algebra.norm R x) = x * j x := by
  classical
  by_cases hfix : j x = x
  · obtain ⟨r, hr⟩ := fixed x hfix
    have hm (i k : Fin 2) :
        Algebra.leftMulMatrix b (algebraMap R S r) i k =
          if i = k then r else 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, ← Algebra.smul_def, map_smul]
      fin_cases i <;> fin_cases k <;> simp [Finsupp.smul_apply]
    rw [← hr, AlgEquiv.commutes, Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
    simp [hm]
  · let M := Algebra.leftMulMatrix b x
    let a : S := algebraMap R S (M 0 0)
    let c : S := algebraMap R S (M 1 0)
    let e : S := algebraMap R S (M 0 1)
    let d : S := algebraMap R S (M 1 1)
    have coords (y : S) : y = b.repr y 0 • b 0 + b.repr y 1 • b 1 := by
      apply b.repr.injective
      ext i
      fin_cases i <;> simp [Finsupp.smul_apply]
    have h0 : x * b 0 = a * b 0 + c * b 1 := by
      simpa only [a, c, M, Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def]
        using coords (x * b 0)
    have h1 : x * b 1 = e * b 0 + d * b 1 := by
      simpa only [e, d, M, Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def]
        using coords (x * b 1)
    let P : S := x*x - (a+d)*x + (a*d-e*c)
    have p0 : P * b 0 = 0 := by
      dsimp only [P]
      linear_combination (x-d)*h0 + c*h1
    have p1 : P * b 1 = 0 := by
      dsimp only [P]
      linear_combination e*h0 + (x-a)*h1
    have hp : P = 0 := by
      calc
        P = P * 1 := (mul_one P).symm
        _ = P * (b.repr (1 : S) 0 • b 0 + b.repr (1 : S) 1 • b 1) :=
          congrArg (fun y : S => P*y) (coords 1)
        _ = algebraMap R S (b.repr (1 : S) 0) * (P * b 0) +
            algebraMap R S (b.repr (1 : S) 1) * (P * b 1) := by
          simp only [Algebra.smul_def]
          ring
        _ = 0 := by rw [p0, p1]; ring
    have hx : x*x - (a+d)*x + (a*d-e*c) = 0 := hp
    have hjx := congrArg j hx
    simp only [map_mul, map_add, map_sub, map_zero, a, c, e, d, AlgEquiv.commutes] at hjx
    change j x * j x - (a+d)*j x + (a*d-e*c) = 0 at hjx
    have hprod : (x-j x)*(x+j x-a-d) = 0 := by
      linear_combination hx - hjx
    have hsum : x+j x-a-d = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (Ne.symm hfix))
    rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two, map_sub, map_mul, map_mul]
    change a*d-e*c = x*j x
    linear_combination hx - x*hsum

/-- Generic fixed-field version of the arbitrary-basis norm theorem.
Normality and integrality supply the fixed scalars; a basis containing
one is no longer needed. The actual geometric section rings must still
be instantiated, and the relative base-change/gluing comparison is
not part of this statement. -/
theorem quadratic_norm_of_normal_generic_fixed
    {R S F E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field E] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    (f : S →ₐ[R] E) (hf : Function.Injective f)
    (b : Module.Basis (Fin 2) R S) (j : S ≃ₐ[R] S)
    (genericFixed : ∀ x : S, j x = x → ∃ y : F, algebraMap F E y = f x)
    (x : S) :
    algebraMap R S (Algebra.norm R x) = x * j x := by
  apply quadratic_norm_of_invariant_scalars b j _ x
  intro u hu
  obtain ⟨y, hy⟩ := genericFixed u hu
  have huI : IsIntegral R u := Algebra.IsIntegral.isIntegral u
  have hfI : IsIntegral R (f u) := huI.map f
  have hyI : IsIntegral R y := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom R F E)
      (IsScalarTower.toAlgHom R F E).injective).mp
    change IsIntegral R (algebraMap F E y)
    rw [hy]
    exact hfI
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hyI
  refine ⟨r, hf ?_⟩
  rw [f.commutes, IsScalarTower.algebraMap_apply R F E, hr, hy]


/-- The quadratic norm comparison is a homogeneous degree-two identity.
It is enough to check it on the two basis elements and their sum.
No cancellation, reducedness, or characteristic restriction is needed. -/
theorem quadratic_norm_of_basis_values
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (b : Module.Basis (Fin 2) R S) (j : S ≃ₐ[R] S)
    (h0 : algebraMap R S (Algebra.norm R (b 0)) = b 0 * j (b 0))
    (h1 : algebraMap R S (Algebra.norm R (b 1)) = b 1 * j (b 1))
    (h01 : algebraMap R S (Algebra.norm R (b 0 + b 1)) =
      (b 0 + b 1) * j (b 0 + b 1)) (x : S) :
    algebraMap R S (Algebra.norm R x) = x * j x := by
  classical
  let D (u : S) : S := algebraMap R S (Algebra.norm R u) - u * j u
  have hm (a c : R) (i k : Fin 2) :
      Algebra.leftMulMatrix b (a • b 0 + c • b 1) i k =
        a * Algebra.leftMulMatrix b (b 0) i k +
        c * Algebra.leftMulMatrix b (b 1) i k := by
    simp only [Algebra.leftMulMatrix_eq_repr_mul, add_mul, smul_mul_assoc,
      map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have hmadd (i k : Fin 2) :
      Algebra.leftMulMatrix b (b 0 + b 1) i k =
        Algebra.leftMulMatrix b (b 0) i k + Algebra.leftMulMatrix b (b 1) i k := by
    simp only [Algebra.leftMulMatrix_eq_repr_mul, add_mul, map_add, Finsupp.add_apply]
  have poly (a c : R) :
      D (a • b 0 + c • b 1) =
        (algebraMap R S a)^2 * D (b 0) +
        algebraMap R S a * algebraMap R S c * (D (b 0 + b 1) - D (b 0) - D (b 1)) +
        (algebraMap R S c)^2 * D (b 1) := by
    simp only [D, Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
    simp only [hm, hmadd]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, AlgEquiv.commutes]
    ring
  have d0 : D (b 0) = 0 := sub_eq_zero.mpr h0
  have d1 : D (b 1) = 0 := sub_eq_zero.mpr h1
  have d01 : D (b 0 + b 1) = 0 := sub_eq_zero.mpr h01
  have coords : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
    apply b.repr.injective
    ext i
    fin_cases i <;> simp [Finsupp.smul_apply]
  have hx : D x = 0 := by
    calc
      D x = D (b.repr x 0 • b 0 + b.repr x 1 • b 1) := congrArg D coords
      _ = 0 := by rw [poly, d0, d1, d01]; ring
  exact sub_eq_zero.mp hx

/-- Transport the local quadratic norm identity to a scalar-extended
rank-two free algebra. The three compatibility inputs are the images
of the basis, equivariance of the ring map, and ordinary determinant
norm base change on original elements. The conclusion concerns ALL
elements of the new algebra, even when it is nonreduced. -/
theorem quadratic_norm_transport
    {R S R' S' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing R'] [CommRing S'] [Algebra R' S']
    (b : Module.Basis (Fin 2) R S) (b' : Module.Basis (Fin 2) R' S')
    (j : S ≃ₐ[R] S) (j' : S' ≃ₐ[R'] S') (g : S →+* S')
    (hBasis : ∀ i, g (b i) = b' i)
    (hInvolution : ∀ u, g (j u) = j' (g u))
    (hNorm : ∀ u, g (algebraMap R S (Algebra.norm R u)) =
      algebraMap R' S' (Algebra.norm R' (g u)))
    (hOriginal : ∀ u, algebraMap R S (Algebra.norm R u) = u * j u)
    (x : S') : algebraMap R' S' (Algebra.norm R' x) = x * j' x := by
  have image (u : S) : algebraMap R' S' (Algebra.norm R' (g u)) =
      g u * j' (g u) := by
    have h := congrArg g (hOriginal u)
    rw [hNorm, map_mul, hInvolution] at h
    exact h
  apply quadratic_norm_of_basis_values b' j'
  · simpa only [hBasis] using image (b 0)
  · simpa only [hBasis] using image (b 1)
  · simpa only [map_add, hBasis] using image (b 0 + b 1)



end
end PaperIIExternal.Priority17
#print axioms PaperIIExternal.Priority17.symmetric_conjugate
#print axioms PaperIIExternal.Priority17.rm_on_primitive_realization
#print axioms PaperIIExternal.Priority17.quotient_eigenspan
#print axioms PaperIIExternal.Priority17.primitive_correspondence
#print axioms PaperIIExternal.Priority17.rm_from_quotient_maps
#print axioms PaperIIExternal.Priority17.fixed_push_from_transfer
#print axioms PaperIIExternal.Priority17.rm_fixed_of_generator
#print axioms PaperIIExternal.Priority17.pull_rotation_sum
#print axioms PaperIIExternal.Priority17.symmetric_rotation_equivariant
#print axioms PaperIIExternal.Priority17.rm_into_fixed_subalgebra

#print axioms PaperIIExternal.Priority17.quadratic_basis_norm
#print axioms PaperIIExternal.Priority17.quadratic_basis_norm_of_invariant_scalars
#print axioms PaperIIExternal.Priority17.quadratic_basis_norm_of_normal_generic_fixed

#print axioms PaperIIExternal.Priority17.quadratic_norm_of_invariant_scalars
#print axioms PaperIIExternal.Priority17.quadratic_norm_of_normal_generic_fixed

#print axioms PaperIIExternal.Priority17.quadratic_norm_of_basis_values
#print axioms PaperIIExternal.Priority17.quadratic_norm_transport
