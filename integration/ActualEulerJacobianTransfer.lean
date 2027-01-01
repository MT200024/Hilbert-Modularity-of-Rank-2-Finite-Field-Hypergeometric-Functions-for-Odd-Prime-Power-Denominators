import Prop15GlobalQuotient
import JacobianNormYoneda
import Priority17
import Mathlib.AlgebraicGeometry.FunctionField

/-! Transfer on represented Jacobians. The first identity uses the
finite locally free rank. For the reverse identity it suffices to
compare line bundles after base change to the source Jacobian. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.RigidifiedPicard Stacks.Picard Stacks.SheafOfModules
open Faltings Faltings.relativePicZeroFunctor
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000


section QuotientSections

/-- Transport a section map between equal scheme morphisms, keeping the
source and target open sets fixed. This avoids dependent rewriting of
the inclusion proof in appLE. -/
private theorem quotient_appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

/-- The actual deck involution on the sections over an inverse-image
open is an algebra automorphism over the target sections. The algebra
structure is the one induced by the actual quotient map, not a
separately supplied algebra structure or involution. -/
def quotientSectionInvolution {X Y : Scheme.{u}} (q : X ⟶ Y) (i : X ⟶ X)
    (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X) (U : Y.Opens) :
    letI := (q.app U).hom.toAlgebra
    Γ(X, q ⁻¹ᵁ U) ≃ₐ[Γ(Y, U)] Γ(X, q ⁻¹ᵁ U) := by
  letI := (q.app U).hom.toAlgebra
  let V := q ⁻¹ᵁ U
  have hv : V ≤ i ⁻¹ᵁ V := by
    intro x hx
    change q (i x) ∈ U
    rw [← Scheme.Hom.comp_apply, h]
    exact hx
  let j := i.appLE V V hv
  have hfix : q.app U ≫ j = q.app U := by
    calc
      _ = (i ≫ q).appLE U V hv :=
        (Scheme.Hom.comp_appLE i q U V hv).symm
      _ = q.appLE U V le_rfl := quotient_appLE_congr h U V hv le_rfl
      _ = q.app U := Scheme.Hom.appLE_eq_app q
  have hcomp : j ≫ j = 𝟙 Γ(X, V) := by
    have h₁ : j ≫ j = (i ≫ i).appLE V V
        (hv.trans ((TopologicalSpace.Opens.map i.base).map (homOfLE hv)).le) :=
      Scheme.Hom.appLE_comp_appLE i i V V V hv hv
    have h₂ : (i ≫ i).appLE V V
        (hv.trans ((TopologicalSpace.Opens.map i.base).map (homOfLE hv)).le) =
        (𝟙 X : X ⟶ X).appLE V V le_rfl :=
      quotient_appLE_congr hsq V V _ le_rfl
    have h₃ : (𝟙 X : X ⟶ X).appLE V V le_rfl =
        (𝟙 X : X ⟶ X).app V :=
      Scheme.Hom.appLE_eq_app (𝟙 X : X ⟶ X) (U := V)
    have h₄ : (𝟙 X : X ⟶ X).app V = 𝟙 Γ(X, V) :=
      Scheme.Hom.id_app V
    exact Eq.trans h₁ (Eq.trans h₂ (Eq.trans h₃ h₄))
  have hinv (x : Γ(X, V)) : j (j x) = x := by
    change (j ≫ j) x = (𝟙 Γ(X, V)) x
    exact congrArg (fun f : Γ(X, V) ⟶ Γ(X, V) => f x) hcomp
  let e : Γ(X, V) ≃+* Γ(X, V) :=
    { toFun := j
      invFun := j
      left_inv := hinv
      right_inv := hinv
      map_mul' := fun x y => map_mul j.hom x y
      map_add' := fun x y => map_add j.hom x y }
  exact { e with
    commutes' := fun r => by
      change j (q.app U r) = q.app U r
      simpa only [CommRingCat.comp_apply] using
        congrArg (fun f : Γ(Y, U) ⟶ Γ(X, V) => f r) hfix }

/-- On a free affine chart of the actual quotient the canonical
geometric norm is the algebra norm. The fixed-scalar and domain
hypotheses are the remaining chart-level geometric inputs. Neither
the norm comparison nor a line-bundle comparison is assumed. -/
theorem quadratic_section_norm_of_fixed_scalars {X Y : Scheme.{u}}
    (q : X ⟶ Y) (i : X ⟶ X) [Stacks.Morphisms.IsFiniteLocallyFree q]
    (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X) (U : Y.affineOpens) :
    letI := (q.app U.val).hom.toAlgebra
    ∀ (hD : IsDomain Γ(X, q ⁻¹ᵁ U.val))
      (b : Module.Basis (Fin 2) Γ(Y, U.val) Γ(X, q ⁻¹ᵁ U.val))
      (fixed : ∀ y : Γ(X, q ⁻¹ᵁ U.val),
        quotientSectionInvolution q i h hsq U.val y = y →
          ∃ r : Γ(Y, U.val), algebraMap Γ(Y, U.val) Γ(X, q ⁻¹ᵁ U.val) r = y)
      (x : Γ(X, q ⁻¹ᵁ U.val)),
      q.app U.val (Stacks.Norm.normApp q U.val x) =
        x * quotientSectionInvolution q i h hsq U.val x := by
  letI := (q.app U.val).hom.toAlgebra
  intro hD b fixed x
  letI := hD
  rw [Stacks.Norm.normApp_affine q U,
    Stacks.Norm.affineLocalNorm_eq_norm_of_free q U (Module.Free.of_basis b)
      (Stacks.Norm.module_finite_and_projective_sections q U).1]
  exact PaperIIExternal.Priority17.quadratic_norm_of_invariant_scalars
    b (quotientSectionInvolution q i h hsq U.val) fixed x

/-- A nontrivial algebra automorphism of a free quadratic domain
extension computes the determinant norm. In contrast to the fixed-scalar
version, this does not assume a description of the invariant ring. -/
theorem quadratic_norm_of_nontrivial_action
    {R S : Type u} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    (b : Module.Basis (Fin 2) R S) (j : S ≃ₐ[R] S)
    (moved : ∃ z : S, j z ≠ z) (x : S) :
    algebraMap R S (Algebra.norm R x) = x * j x := by
  classical
  let tr (y : S) : S :=
    algebraMap R S (Algebra.leftMulMatrix b y 0 0 +
      Algebra.leftMulMatrix b y 1 1)
  have tr_add (y z : S) : tr (y + z) = tr y + tr z := by
    simp only [tr, Algebra.leftMulMatrix_eq_repr_mul, add_mul, map_add,
      Finsupp.add_apply]
    ring
  have charEq (y : S) :
      y*y - tr y*y + algebraMap R S (Algebra.norm R y) = 0 := by
    let M := Algebra.leftMulMatrix b y
    let a : S := algebraMap R S (M 0 0)
    let c : S := algebraMap R S (M 1 0)
    let e : S := algebraMap R S (M 0 1)
    let d : S := algebraMap R S (M 1 1)
    have coords (w : S) : w = b.repr w 0 • b 0 + b.repr w 1 • b 1 := by
      apply b.repr.injective
      ext i
      fin_cases i <;> simp [Finsupp.smul_apply]
    have h0 : y * b 0 = a * b 0 + c * b 1 := by
      simpa only [a, c, M, Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def]
        using coords (y * b 0)
    have h1 : y * b 1 = e * b 0 + d * b 1 := by
      simpa only [e, d, M, Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def]
        using coords (y * b 1)
    let P : S := y*y - (a+d)*y + (a*d-e*c)
    have p0 : P * b 0 = 0 := by
      dsimp only [P]
      linear_combination (y-d)*h0 + c*h1
    have p1 : P * b 1 = 0 := by
      dsimp only [P]
      linear_combination e*h0 + (y-a)*h1
    have hp : P = 0 := by
      calc
        P = P * 1 := (mul_one P).symm
        _ = P * (b.repr (1 : S) 0 • b 0 + b.repr (1 : S) 1 • b 1) :=
          congrArg (fun w : S => P*w) (coords 1)
        _ = algebraMap R S (b.repr (1 : S) 0) * (P * b 0) +
            algebraMap R S (b.repr (1 : S) 1) * (P * b 1) := by
          simp only [Algebra.smul_def]
          ring
        _ = 0 := by rw [p0, p1]; ring
    rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two, map_sub, map_mul, map_mul]
    change y*y - tr y*y + (a*d-e*c) = 0
    have hp' : y*y - (a+d)*y + (a*d-e*c) = 0 := hp
    simpa only [tr, map_add, a, d, M] using hp'
  have trace_moved (y : S) (hy : j y ≠ y) : tr y = y+j y := by
    have hy0 := charEq y
    have hjtr : j (tr y) = tr y := by
      dsimp only [tr]
      exact j.commutes _
    have hjy := congrArg j hy0
    simp only [map_mul, map_sub, map_add, map_zero, hjtr, AlgEquiv.commutes] at hjy
    have hprod : (y-j y)*(y+j y-tr y) = 0 := by
      linear_combination hy0 - hjy
    have hsum := (mul_eq_zero.mp hprod).resolve_left
      (sub_ne_zero.mpr (Ne.symm hy))
    linear_combination -hsum
  have htr : tr x = x+j x := by
    by_cases hx : j x = x
    · obtain ⟨z, hz⟩ := moved
      have hxz : j (x+z) ≠ x+z := by
        intro h
        apply hz
        exact add_left_cancel (by simpa only [map_add, hx] using h)
      have h := trace_moved (x+z) hxz
      rw [tr_add, trace_moved z hz, map_add] at h
      linear_combination h
    · exact trace_moved x hx
  have he := charEq x
  rw [htr] at he
  linear_combination he

/-- The actual section norm is the product with the actual deck action
on a free affine chart, provided that action moves some section. -/
theorem quadratic_section_norm_of_nontrivial_action {X Y : Scheme.{u}}
    (q : X ⟶ Y) (i : X ⟶ X) [Stacks.Morphisms.IsFiniteLocallyFree q]
    (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X) (U : Y.affineOpens) :
    letI := (q.app U.val).hom.toAlgebra
    ∀ (hD : IsDomain Γ(X, q ⁻¹ᵁ U.val))
      (b : Module.Basis (Fin 2) Γ(Y, U.val) Γ(X, q ⁻¹ᵁ U.val))
      (moved : ∃ z : Γ(X, q ⁻¹ᵁ U.val),
        quotientSectionInvolution q i h hsq U.val z ≠ z)
      (x : Γ(X, q ⁻¹ᵁ U.val)),
      q.app U.val (Stacks.Norm.normApp q U.val x) =
        x * quotientSectionInvolution q i h hsq U.val x := by
  letI := (q.app U.val).hom.toAlgebra
  intro hD b moved x
  letI := hD
  rw [Stacks.Norm.normApp_affine q U,
    Stacks.Norm.affineLocalNorm_eq_norm_of_free q U (Module.Free.of_basis b)
      (Stacks.Norm.module_finite_and_projective_sections q U).1]
  exact quadratic_norm_of_nontrivial_action
    b (quotientSectionInvolution q i h hsq U.val) moved x


/-- Nontrivial action on the generic stalk forces nontriviality on
every invariant nonempty affine open of an integral scheme. The
generic action is the actual stalk map, with its source identified
using specialization. No section-level nontriviality is assumed. -/
theorem affine_action_nontrivial_of_generic {X : Scheme.{u}} [IsIntegral X]
    (i : X ⟶ X) (V : X.Opens) [Nonempty V] (hV : IsAffineOpen V)
    (hv : V ≤ i ⁻¹ᵁ V)
    (hsp : i (genericPoint X) ⤳ genericPoint X)
    (hn : X.presheaf.stalkSpecializes hsp ≫ i.stalkMap (genericPoint X) ≠
      𝟙 X.functionField) :
    ∃ z : Γ(X, V), i.appLE V V hv z ≠ z := by
  classical
  by_contra! hfix
  letI := functionField_isFractionRing_of_isAffineOpen X V hV
  have hη : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
      (by simpa using (inferInstance : Nonempty V))
  have hη' : i (genericPoint X) ∈ V := hv hη
  let F : X.functionField ⟶ X.functionField :=
    X.presheaf.stalkSpecializes hsp ≫ i.stalkMap (genericPoint X)
  have hg (z : Γ(X, V)) : F (X.germToFunctionField V z) =
      X.germToFunctionField V z := by
    have e : X.presheaf.stalkSpecializes hsp (X.germToFunctionField V z) =
        X.presheaf.germ V (i (genericPoint X)) hη' z := by
      simpa only [CommRingCat.comp_apply] using
        congrArg (fun f : Γ(X, V) ⟶ X.presheaf.stalk (i (genericPoint X)) => f z)
          (X.presheaf.germ_stalkSpecializes hη hsp)
    calc
      F (X.germToFunctionField V z) =
          X.presheaf.germ (i ⁻¹ᵁ V) (genericPoint X) hη' (i.app V z) := by
        change i.stalkMap (genericPoint X)
          (X.presheaf.stalkSpecializes hsp (X.germToFunctionField V z)) = _
        rw [e, Scheme.Hom.germ_stalkMap_apply]
      _ = X.germToFunctionField V (i.appLE V V hv z) := by
        change _ = X.presheaf.germ V (genericPoint X) hη (i.appLE V V hv z)
        simp only [Scheme.Hom.appLE, CommRingCat.comp_apply,
          X.presheaf.germ_res_apply]
      _ = X.germToFunctionField V z :=
        congrArg (fun w : Γ(X, V) => X.germToFunctionField V w) (hfix z)
  apply hn
  change F = 𝟙 X.functionField
  apply CommRingCat.hom_ext
  apply IsFractionRing.ringHom_ext (A := Γ(X, V))
  exact hg

/-- The section norm on an invariant nonempty free affine chart of
an integral source follows from the actual nontrivial generic action.
The remaining generic-action and basis conditions are explicit. -/
theorem quadratic_section_norm_of_generic_action {X Y : Scheme.{u}} [IsIntegral X]
    (q : X ⟶ Y) (i : X ⟶ X) [Stacks.Morphisms.IsFiniteLocallyFree q]
    (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X) (U : Y.affineOpens)
    [Nonempty (q ⁻¹ᵁ U.val : X.Opens)]
    (hV : IsAffineOpen (q ⁻¹ᵁ U.val))
    (hsp : i (genericPoint X) ⤳ genericPoint X)
    (hn : X.presheaf.stalkSpecializes hsp ≫ i.stalkMap (genericPoint X) ≠
      𝟙 X.functionField) :
    letI := (q.app U.val).hom.toAlgebra
    ∀ (b : Module.Basis (Fin 2) Γ(Y, U.val) Γ(X, q ⁻¹ᵁ U.val))
      (x : Γ(X, q ⁻¹ᵁ U.val)),
      q.app U.val (Stacks.Norm.normApp q U.val x) =
        x * quotientSectionInvolution q i h hsq U.val x := by
  letI := (q.app U.val).hom.toAlgebra
  intro b x
  let V := q ⁻¹ᵁ U.val
  have hv : V ≤ i ⁻¹ᵁ V := by
    intro y hy
    change q (i y) ∈ U.val
    rw [← Scheme.Hom.comp_apply, h]
    exact hy
  obtain ⟨z, hz⟩ := affine_action_nontrivial_of_generic i V hV hv hsp hn
  apply quadratic_section_norm_of_nontrivial_action q i h hsq U
    (inferInstance : IsDomain Γ(X, q ⁻¹ᵁ U.val)) b _ x
  refine ⟨z, ?_⟩
  change i.appLE V V hv z ≠ z
  exact hz

end QuotientSections

section EulerGenericAction
open PaperIIExternal.NormalizedEuler

set_option backward.isDefEq.respectTransparency false in
/-- The actual Euler involution moves the generic stalk.  Transport the
known Kummer-coordinate inequality through counit naturality and the
comparison between the rational map and the actual dominant scheme map. -/
theorem euler_generic_action_nontrivial (K : Type u) [Field K] [CharZero K] (xi : K)
    (n : ℕ) (hn : n ≠ 0) (hx : xi ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))] :
    let X := eulerProjectiveCurve K xi n hn
    let f := eulerInvolutionCurveMap K xi n hn hx
    let i := f.hom.hom.left
    letI : IsCurve K X.obj.obj.hom := X.property.1
    ∀ hsp : i (genericPoint X.obj.obj.left) ⤳ genericPoint X.obj.obj.left,
      X.obj.obj.left.presheaf.stalkSpecializes hsp ≫
        i.stalkMap (genericPoint X.obj.obj.left) ≠
      𝟙 X.obj.obj.left.functionField := by
  let X := eulerProjectiveCurve K xi n hn
  let f : X ⟶ X := eulerInvolutionCurveMap K xi n hn hx
  let i := f.hom.hom.left
  letI : IsCurve K X.obj.obj.hom := X.property.1
  letI : IsDominant i := f.hom.property
  change ∀ hsp : i (genericPoint X.obj.obj.left) ⤳ genericPoint X.obj.obj.left,
    X.obj.obj.left.presheaf.stalkSpecializes hsp ≫
      i.stalkMap (genericPoint X.obj.obj.left) ≠ 𝟙 X.obj.obj.left.functionField
  intro hsp hbad
  let V := ((normalProjectiveCurveToCurve K).obj X).obj
  let g : V.Hom V := ((normalProjectiveCurveToCurve K).map f).hom
  have he : (fieldHomOfRationalMap V V g).toRingHom =
      dominantFunctionFieldMap i :=
    actualRationalMap_fieldHom_eq K V V g i rfl
  rw [← functionFieldMap_eq_dominantFunctionFieldMap i] at he
  have hidentity : (fieldHomOfRationalMap V V g).toRingHom =
      RingHom.id V.toScheme.functionField := by
    rw [he]
    change (X.obj.obj.left.presheaf.stalkSpecializes hsp ≫
      i.stalkMap (genericPoint X.obj.obj.left)).hom = RingHom.id _
    exact congrArg CommRingCat.Hom.hom hbad
  let A := (eulerProjectiveEquiv K).functor.obj X
  let e : EulerField K xi n ≃+* A.unop.obj.obj :=
    oppositeFieldIsoRingEquiv K (eulerProjectiveFieldIso K xi n hn)
  let z := uCoordinate K xi n
  have hc := congrArg
    (fun t : A ⟶ Opposite.op (eulerFieldObject K xi n hn) =>
      t.unop.hom.hom.hom z)
    (eulerCurveHom_fieldIso_naturality K xi n n hn hn
      (inversionHom K xi n hx))
  change (fieldHomOfRationalMap V V g).toRingHom (e z) =
    e (inversionHom K xi n hx z) at hc
  rw [hidentity, RingHom.id_apply] at hc
  have hz : z = inversionHom K xi n hx z := e.injective hc
  rw [inversionHom_u] at hz
  exact uCoordinate_inv_ne_self K xi n hn hz.symm


set_option backward.isDefEq.respectTransparency false in
/-- On a nonempty free affine chart of the actual Euler--Dickson quotient,
the geometric section norm equals the product with the actual involution.
The quotient rank, deck relations and generic nontriviality are proved,
rather than supplied by the caller. The local basis and affineness of the
inverse-image chart are explicit prerequisites. -/
theorem euler_section_norm_on_free_chart
    (K : Type u) [Field K] [CharZero K] (xi : K) (k : ℕ) (hx : xi ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))]
    (U : (dicksonProjectiveModel K xi k hx).obj.obj.left.affineOpens) :
    let X := eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))
    let q := (eulerGlobalQuotient K xi k hx).hom.hom.left
    let i := (eulerInvolutionCurveMap K xi (2*k+1)
      (Nat.succ_ne_zero (2*k)) hx).hom.hom.left
    letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2 :=
      eulerGlobalQuotient_finiteLocallyFree_rank_two K xi k hx
    letI : Stacks.Morphisms.IsFiniteLocallyFree q :=
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree q 2
    letI := (q.app U.val).hom.toAlgebra
    ∃ (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X.obj.obj.left),
      ∀ (_ : Nonempty (q ⁻¹ᵁ U.val : X.obj.obj.left.Opens))
        (_ : IsAffineOpen (q ⁻¹ᵁ U.val))
        (b : Module.Basis (Fin 2) Γ((dicksonProjectiveModel K xi k hx).obj.obj.left, U.val) Γ(X.obj.obj.left, q ⁻¹ᵁ U.val))
        (x : Γ(X.obj.obj.left, q ⁻¹ᵁ U.val)),
        q.app U.val (Stacks.Norm.normApp q U.val x) =
          x * quotientSectionInvolution q i h hsq U.val x := by
  let X := eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))
  let Y := dicksonProjectiveModel K xi k hx
  let f : X ⟶ Y := eulerGlobalQuotient K xi k hx
  let g : X ⟶ X := eulerInvolutionCurveMap K xi (2*k+1)
    (Nat.succ_ne_zero (2*k)) hx
  let q := f.hom.hom.left
  let i := g.hom.hom.left
  letI : IsCurve K X.obj.obj.hom := X.property.1
  letI : IsDominant i := g.hom.property
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2 :=
    eulerGlobalQuotient_finiteLocallyFree_rank_two K xi k hx
  letI : Stacks.Morphisms.IsFiniteLocallyFree q :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree q 2
  letI := (q.app U.val).hom.toAlgebra
  have h : i ≫ q = q := by
    exact congrArg (fun a : X ⟶ Y => a.hom.hom.left)
      (eulerGlobalQuotient_invariant K xi k hx)
  have hsq : i ≫ i = 𝟙 X.obj.obj.left := by
    exact congrArg (fun a : X ⟶ X => a.hom.hom.left)
      (eulerInvolutionCurveMap_square K xi (2*k+1)
        (Nat.succ_ne_zero (2*k)) hx)
  have hsp : i (genericPoint X.obj.obj.left) ⤳ genericPoint X.obj.obj.left := by
    rw [map_genericPoint_of_isDominant i]
    exact (genericPoint_spec X.obj.obj.left).specializes trivial
  refine ⟨h, hsq, ?_⟩
  intro hne hV b x
  letI := hne
  exact quadratic_section_norm_of_generic_action q i h hsq U hV hsp
    (euler_generic_action_nontrivial K xi (2*k+1)
      (Nat.succ_ne_zero (2*k)) hx hsp) b x

end EulerGenericAction

section Transfer
variable {L : Type u} [Field L] [CharZero L] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
variable [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]
variable (q : X ⟶ Y) (hq : q ≫ sY = sX) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2]
variable (i : X ⟶ X) (hi : i ≫ sX = sX)

/-- The comparison is needed only on the chosen representative of a
degree-zero class, not on all line bundles over the test scheme. -/
theorem quadratic_picZero_transfer_of_representative (T : Over (Spec (.of L)))
    (w : degreeZero sX T)
    (bundle : let c := smallEquiv (bc sX T) w.val
      pullbackPicardHom (overCurveMap sX sY q hq T)
        (overPicardNorm sX sY q hq 2 (by decide) T c) =
      c + pullbackPicardHom (overCurveMap sX sX i hi T) c) :
    let z : (relativePicZeroFunctor L sX).obj (op T) :=
      QuotientAddGroup.mk' (baseClasses sX T) w
    (picZeroPullback sX sY q hq).app (op T)
      ((picZeroNorm sX sY q hq 2 (by decide)).app (op T) z) =
    z + (picZeroPullback sX sX i hi).app (op T) z := by
  dsimp only
  let P := degreeZeroHom sY sX
    (fun U => pullbackPicardHom (overCurveMap sX sY q hq U))
    (fun a c => overPicardPullback_natural sX sY q hq a c) T
  let N := degreeZeroHom sX sY (overPicardNorm sX sY q hq 2 (by decide))
    (fun a c => overPicardNorm_natural sX sY q hq 2 (by decide) a c) T
  let I := degreeZeroHom sX sX
    (fun U => pullbackPicardHom (overCurveMap sX sX i hi U))
    (fun a c => overPicardPullback_natural sX sX i hi a c) T
  have h : P (N w) = w + I w := by
    apply Subtype.ext
    apply (smallEquiv (bc sX T)).injective
    change smallEquiv _ (smallPicardMap sY sX
      (fun U => pullbackPicardHom (overCurveMap sX sY q hq U)) T
      (smallPicardMap sX sY (overPicardNorm sX sY q hq 2 (by decide)) T w.val)) =
      smallEquiv _ (w.val + smallPicardMap sX sX
        (fun U => pullbackPicardHom (overCurveMap sX sX i hi U)) T w.val)
    rw [smallPicardMap_class,smallPicardMap_class,map_add,smallPicardMap_class]
    exact bundle
  change (QuotientAddGroup.mk' (baseClasses sX T)) (P (N w)) =
    (QuotientAddGroup.mk' (baseClasses sX T)) w +
    (QuotientAddGroup.mk' (baseClasses sX T)) (I w)
  rw [h,map_add]

/-- Pass the pullback of the norm from line bundles to degree-zero
classes modulo classes from the base, including the involution term. -/
theorem quadratic_picZero_transfer (T : Over (Spec (.of L)))
    (bundle : ∀ c : (bc sX T).picardGroup,
      pullbackPicardHom (overCurveMap sX sY q hq T)
        (overPicardNorm sX sY q hq 2 (by decide) T c) =
      c + pullbackPicardHom (overCurveMap sX sX i hi T) c)
    (z : (relativePicZeroFunctor L sX).obj (op T)) :
    (picZeroPullback sX sY q hq).app (op T)
      ((picZeroNorm sX sY q hq 2 (by decide)).app (op T) z) =
    z + (picZeroPullback sX sX i hi).app (op T) z := by
  have hs : Function.Surjective (fun w : degreeZero sX T =>
      (QuotientAddGroup.mk' (baseClasses sX T) w :
        (relativePicZeroFunctor L sX).obj (op T))) :=
    QuotientAddGroup.mk'_surjective (baseClasses sX T)
  obtain ⟨w,rfl⟩ := hs z
  exact quadratic_picZero_transfer_of_representative sX sY q hq i hi T w (bundle _)

variable (JX : Jacobian L sX) (JY : Jacobian L sY)
variable (σX : Spec (.of L) ⟶ X) (hσX : σX ≫ sX = 𝟙 _)
variable (σY : Spec (.of L) ⟶ Y) (hσY : σY ≫ sY = 𝟙 _)

/-- It suffices to compare the actual norm on a single degree-zero
representative of the universal point of the Jacobian. The condition
on the representative is membership in the identity's Yoneda class,
not the desired endomorphism identity. -/
theorem quadratic_jacobian_transfer_of_universal_representative
    (w : degreeZero sX JX.J)
    (hw : JX.ι.app (op JX.J)
      (QuotientAddGroup.mk' (baseClasses sX JX.J) w) = 𝟙 JX.J)
    (bundle : let c := smallEquiv (bc sX JX.J) w.val
      pullbackPicardHom (overCurveMap sX sY q hq JX.J)
        (overPicardNorm sX sY q hq 2 (by decide) JX.J c) =
      c + pullbackPicardHom (overCurveMap sX sX i hi JX.J) c) :
    jacobianNorm sX sY q hq 2 (by decide) JX JY σX hσX ≫
        jacobianPullback sX sY q hq JX JY σY hσY =
      (𝟙 JX.J) * jacobianPullback sX sX i hi JX JX σX hσX := by
  let z : (relativePicZeroFunctor L sX).obj (op JX.J) :=
    QuotientAddGroup.mk' (baseClasses sX JX.J) w
  have hz : JX.ι.app (op JX.J) z = 𝟙 JX.J := hw
  have e : (picZeroPullback sX sY q hq).app (op JX.J)
      ((picZeroNorm sX sY q hq 2 (by decide)).app (op JX.J) z) =
    z + (picZeroPullback sX sX i hi).app (op JX.J) z :=
    quadratic_picZero_transfer_of_representative sX sY q hq i hi JX.J w bundle
  have h : JX.ι.app (op JX.J) z ≫ jacobianNorm sX sY q hq 2 (by decide) JX JY σX hσX ≫
        jacobianPullback sX sY q hq JX JY σY hσY =
      (show JX.J ⟶ JX.J from JX.ι.app (op JX.J) z) *
        (JX.ι.app (op JX.J) z ≫ jacobianPullback sX sX i hi JX JX σX hσX) := by
    unfold jacobianNorm jacobianPullback
    rw [← Category.assoc,representedPicZeroMap_class,representedPicZeroMap_class,
        representedPicZeroMap_class,e]
    exact JX.map_add (op JX.J) z _
  rw [hz,Category.id_comp,Category.id_comp] at h
  exact h
theorem quadratic_jacobian_transfer
    (bundle : ∀ c : (bc sX JX.J).picardGroup,
      pullbackPicardHom (overCurveMap sX sY q hq JX.J)
        (overPicardNorm sX sY q hq 2 (by decide) JX.J c) =
      c + pullbackPicardHom (overCurveMap sX sX i hi JX.J) c) :
    jacobianNorm sX sY q hq 2 (by decide) JX JY σX hσX ≫
        jacobianPullback sX sY q hq JX JY σY hσY =
      (𝟙 JX.J) * jacobianPullback sX sX i hi JX JX σX hσX := by
  let z : (relativePicZeroFunctor L sX).obj (op JX.J) :=
    (pointedJacobianIso sX JX σX hσX).inv.app (op JX.J) (𝟙 JX.J)
  have hz : JX.ι.app (op JX.J) z = 𝟙 JX.J :=
    jacobian_iota_representative sX JX σX hσX JX.J (𝟙 JX.J)
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective (baseClasses sX JX.J) z
  have hw' : JX.ι.app (op JX.J)
      (QuotientAddGroup.mk' (baseClasses sX JX.J) w) = 𝟙 JX.J := by
    change (QuotientAddGroup.mk' (baseClasses sX JX.J) w :
      (relativePicZeroFunctor L sX).obj (op JX.J)) = z at hw
    rw [hw]
    exact hz
  exact quadratic_jacobian_transfer_of_universal_representative
    sX sY q hq i hi JX JY σX hσX σY hσY w hw' (bundle _)

end Transfer

section Euler
open PaperIIExternal.NormalizedEuler
variable (K : Type u) [Field K] [CharZero K] (xi : K) (k : ℕ)
  [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))] (hx : xi ≠ 0)
variable [IsSmoothProjectiveCurve K ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)] [IsSmoothProjectiveCurve K ((dicksonProjectiveModel K xi k hx).obj.obj.hom)]
  [Stacks.Morphisms.IsFiniteLocallyFreeOfRank (((eulerGlobalQuotient K xi k hx).hom.hom)).left 2]
  (JX : Jacobian K ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)) (JY : Jacobian K ((dicksonProjectiveModel K xi k hx).obj.obj.hom))
  (σ : Spec (.of K) ⟶ (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.left)
  (hσ : σ ≫ ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) = 𝟙 _)

/-- The image of a single source section suffices for the two
represented maps. Smoothness, the section, and finite locally free
rank on the normal models are explicit prerequisites. -/
theorem euler_jacobian_norm_pullback :
    let τ := σ ≫ (((eulerGlobalQuotient K xi k hx).hom.hom)).left
    let hτ : τ ≫ ((dicksonProjectiveModel K xi k hx).obj.obj.hom) = 𝟙 _ := by
      unfold τ
      rw [Category.assoc,Over.w ((eulerGlobalQuotient K xi k hx).hom.hom),hσ]
    jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) JX JY τ hτ ≫
      jacobianNorm ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) 2 (by decide) JX JY σ hσ =
        (𝟙 JY.J) ^ (2 : ℤ) := by
  intro τ hτ
  exact jacobian_norm_pullback_multiplication ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) JX JY σ hσ
    (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) 2 (by decide) τ hτ

/-- The other composite uses the original Euler involution, with
the line bundle norm comparison over the source Jacobian explicit. -/
theorem euler_jacobian_pullback_norm
    (bundle : ∀ c : (bc ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) JX.J).picardGroup,
      pullbackPicardHom (overCurveMap ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) JX.J)
        (overPicardNorm ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) 2 (by decide) JX.J c) =
      c + pullbackPicardHom (overCurveMap ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) (((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) JX.J) c) :
    let τ := σ ≫ (((eulerGlobalQuotient K xi k hx).hom.hom)).left
    let hτ : τ ≫ ((dicksonProjectiveModel K xi k hx).obj.obj.hom) = 𝟙 _ := by
      unfold τ
      rw [Category.assoc,Over.w ((eulerGlobalQuotient K xi k hx).hom.hom),hσ]
    jacobianNorm ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) 2 (by decide) JX JY σ hσ ≫
      jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) JX JY τ hτ =
        (𝟙 JX.J) * jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) (((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) JX JX σ hσ := by
  intro τ hτ
  exact quadratic_jacobian_transfer ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom))
    (((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) JX JY σ hσ τ hτ bundle

end Euler

section EulerRankProved
open PaperIIExternal.NormalizedEuler
variable (K : Type u) [Field K] [CharZero K] (xi : K) (k : ℕ)
  [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))] (hx : xi ≠ 0)
variable [IsSmoothProjectiveCurve K ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)] [IsSmoothProjectiveCurve K ((dicksonProjectiveModel K xi k hx).obj.obj.hom)]
  (JX : Jacobian K ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)) (JY : Jacobian K ((dicksonProjectiveModel K xi k hx).obj.obj.hom))
  (σ : Spec (.of K) ⟶ (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.left)
  (hσ : σ ≫ ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) = 𝟙 _)

/-- Specialize the represented norm-pullback relation to the actual
Euler quotient using its proved finite locally free rank, rather than
requiring that rank as an input. Smooth projective structure and the
source rational section remain explicit prerequisites. -/
theorem euler_jacobian_norm_pullback_rank_proved :
    letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (((eulerGlobalQuotient K xi k hx).hom.hom)).left 2 :=
        eulerGlobalQuotient_finiteLocallyFree_rank_two K xi k hx
    let τ := σ ≫ (((eulerGlobalQuotient K xi k hx).hom.hom)).left
    let hτ : τ ≫ ((dicksonProjectiveModel K xi k hx).obj.obj.hom) = 𝟙 _ := by
      unfold τ
      rw [Category.assoc,Over.w ((eulerGlobalQuotient K xi k hx).hom.hom),hσ]
    jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) JX JY τ hτ ≫
      jacobianNorm ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) 2 (by decide) JX JY σ hσ =
        (𝟙 JY.J) ^ (2 : ℤ) := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (((eulerGlobalQuotient K xi k hx).hom.hom)).left 2 :=
    eulerGlobalQuotient_finiteLocallyFree_rank_two K xi k hx
  exact euler_jacobian_norm_pullback K xi k hx JX JY σ hσ

end EulerRankProved
end
end PaperIIExternal.RelativeNorm
#print axioms PaperIIExternal.RelativeNorm.quadratic_picZero_transfer_of_representative
#print axioms PaperIIExternal.RelativeNorm.quadratic_picZero_transfer
#print axioms PaperIIExternal.RelativeNorm.quadratic_jacobian_transfer_of_universal_representative
#print axioms PaperIIExternal.RelativeNorm.quadratic_jacobian_transfer
#print axioms PaperIIExternal.RelativeNorm.euler_jacobian_norm_pullback
#print axioms PaperIIExternal.RelativeNorm.euler_jacobian_pullback_norm

#print axioms PaperIIExternal.RelativeNorm.euler_jacobian_norm_pullback_rank_proved
#print axioms PaperIIExternal.RelativeNorm.quotientSectionInvolution
#print axioms PaperIIExternal.RelativeNorm.quadratic_section_norm_of_fixed_scalars
#print axioms PaperIIExternal.RelativeNorm.quadratic_norm_of_nontrivial_action
#print axioms PaperIIExternal.RelativeNorm.quadratic_section_norm_of_nontrivial_action

#print axioms PaperIIExternal.RelativeNorm.affine_action_nontrivial_of_generic
#print axioms PaperIIExternal.RelativeNorm.quadratic_section_norm_of_generic_action
#print axioms PaperIIExternal.RelativeNorm.euler_generic_action_nontrivial

#print axioms PaperIIExternal.RelativeNorm.euler_section_norm_on_free_chart
