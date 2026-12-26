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

end
end PaperIIExternal.Priority17
#print axioms PaperIIExternal.Priority17.symmetric_conjugate
#print axioms PaperIIExternal.Priority17.rm_on_primitive_realization
