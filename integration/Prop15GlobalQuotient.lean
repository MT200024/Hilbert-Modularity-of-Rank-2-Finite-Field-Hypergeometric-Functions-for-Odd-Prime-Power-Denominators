import ActualEulerProjectiveModel
import Prop15InvariantField
import Mathlib.LinearAlgebra.Dimension.Finrank
import StacksFrontier.AlgebraicGeometry.Curves.SeparableClosedPoint
import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzFormula
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroProjectiveLine

/-! The global degree-two quotient with target the normal projective
model of the Dickson fixed field. Comparison with the separately
glued model, and transport to its Picard functor, are separate steps. -/
namespace PaperIIExternal.NormalizedEuler
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
variable (K : Type u) [Field K] (xi : K) (k : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))] [CharZero K]
local notation "NN" => (2*k+1)
local notation "NNpos" => (Nat.succ_ne_zero (2*k))
local notation "DD" => dicksonInvariantField K xi k

def dicksonFieldObject (hx : xi ≠ 0) : FinitelyGeneratedFieldExtensionTrdegOne K :=
  ⟨⟨CommAlgCat.of K ↥DD,
    ⟨Field.toIsField _, dicksonInvariantField_finiteType K xi k⟩⟩,
    (dicksonInvariantField_trdeg K xi k hx).trans
      (eulerField_trdeg K xi NN NNpos)⟩

def dicksonProjectiveModel (hx : xi ≠ 0) : NormalProjectiveCurve K :=
  (eulerProjectiveEquiv K).inverse.obj (Opposite.op (dicksonFieldObject K xi k hx))

def dicksonFieldInclusion (hx : xi ≠ 0) :
    dicksonFieldObject K xi k hx ⟶ eulerFieldObject K xi NN NNpos :=
  ObjectProperty.homMk (ObjectProperty.homMk
    (CommAlgCat.ofHom (dicksonInvariantField K xi k).val))

def eulerGlobalQuotient (hx : xi ≠ 0) :
    eulerProjectiveCurve K xi NN NNpos ⟶ dicksonProjectiveModel K xi k hx :=
  (eulerProjectiveEquiv K).inverse.map (dicksonFieldInclusion K xi k hx).op

def dicksonModelFieldIso (hx : xi ≠ 0) :
    (eulerProjectiveEquiv K).functor.obj (dicksonProjectiveModel K xi k hx) ≅
      Opposite.op (dicksonFieldObject K xi k hx) :=
  (eulerProjectiveEquiv K).counitIso.app _

theorem eulerGlobalQuotient_pullback (hx : xi ≠ 0) :
    (eulerProjectiveEquiv K).functor.map (eulerGlobalQuotient K xi k hx) ≫
        (dicksonModelFieldIso K xi k hx).hom =
      (eulerProjectiveFieldIso K xi NN NNpos).hom ≫ (dicksonFieldInclusion K xi k hx).op :=
  (eulerProjectiveEquiv K).counitIso.hom.naturality (dicksonFieldInclusion K xi k hx).op

/-- Extract the underlying ring equivalence from the actual opposite
function-field category isomorphism. The direction reverses because
the curve functor is contravariant on fields. -/
def oppositeFieldIsoRingEquiv
    {A B : (FinitelyGeneratedFieldExtensionTrdegOne K)ᵒᵖ}
    (e : A ≅ B) : B.unop.obj.obj ≃+* A.unop.obj.obj where
  toFun := e.hom.unop.hom.hom.hom
  invFun := e.inv.unop.hom.hom.hom
  left_inv := by
    intro x
    exact congrArg (fun f : B ⟶ B => f.unop.hom.hom.hom x) e.inv_hom_id
  right_inv := by
    intro x
    exact congrArg (fun f : A ⟶ A => f.unop.hom.hom.hom x) e.hom_inv_id
  map_mul' := map_mul e.hom.unop.hom.hom.hom
  map_add' := map_add e.hom.unop.hom.hom.hom

/-- Exact degree of the morphism on the fields obtained by applying the
normal-projective-curve anti-equivalence, with the algebra structure
induced by this actual morphism. Transport the known degree through
the counit isomorphisms, rather than assuming a rank-two scheme map. -/
theorem eulerGlobalQuotient_field_finrank (hx : xi ≠ 0) :
    let X := (eulerProjectiveEquiv K).functor.obj (eulerProjectiveCurve K xi NN NNpos)
    let Y := (eulerProjectiveEquiv K).functor.obj (dicksonProjectiveModel K xi k hx)
    let f := (eulerProjectiveEquiv K).functor.map (eulerGlobalQuotient K xi k hx)
    letI : Algebra Y.unop.obj.obj X.unop.obj.obj := f.unop.hom.hom.hom.toRingHom.toAlgebra
    Module.finrank Y.unop.obj.obj X.unop.obj.obj = 2 := by
  let X := (eulerProjectiveEquiv K).functor.obj (eulerProjectiveCurve K xi NN NNpos)
  let Y := (eulerProjectiveEquiv K).functor.obj (dicksonProjectiveModel K xi k hx)
  let f : X ⟶ Y := (eulerProjectiveEquiv K).functor.map (eulerGlobalQuotient K xi k hx)
  letI : Algebra Y.unop.obj.obj X.unop.obj.obj := f.unop.hom.hom.hom.toRingHom.toAlgebra
  let eX : EulerField K xi NN ≃+* X.unop.obj.obj :=
    oppositeFieldIsoRingEquiv K (eulerProjectiveFieldIso K xi NN NNpos)
  let eY : DD ≃+* Y.unop.obj.obj :=
    oppositeFieldIsoRingEquiv K (dicksonModelFieldIso K xi k hx)
  have hc : (algebraMap Y.unop.obj.obj X.unop.obj.obj).comp eY.toRingHom =
      eX.toRingHom.comp (algebraMap DD (EulerField K xi NN)) := by
    apply RingHom.ext
    intro x
    exact congrArg
      (fun t : X ⟶ Opposite.op (dicksonFieldObject K xi k hx) =>
        t.unop.hom.hom.hom x)
      (eulerGlobalQuotient_pullback K xi k hx)
  exact (Algebra.finrank_eq_of_equiv_equiv eY eX hc).symm.trans
    (dicksonInvariantField_degree K xi k hx)

/-- A dominant morphism and its associated rational map induce the same
map on the generic stalks. Compare the two maps after composing their
spectra with the canonical monomorphism from the generic point. -/
theorem actualRationalMap_fieldHom_eq
    (V W : Variety K) (g : V.Hom W) (q : V.toScheme ⟶ W.toScheme)
    [IsDominant q] (hg : g.toRationalMap = q.toRationalMap) :
    (fieldHomOfRationalMap V W g).toRingHom = dominantFunctionFieldMap q := by
  rw [← functionFieldMap_eq_dominantFunctionFieldMap q]
  have h : CommRingCat.ofHom (fieldHomOfRationalMap V W g).toRingHom =
      CommRingCat.ofHom (functionFieldMap q) := by
    apply Spec.map_injective
    apply (cancel_mono (W.toScheme.fromSpecStalk (genericPoint W.toScheme))).mp
    rw [fieldHomOfRationalMap_specMap, hg, functionFieldMap_fromSpecStalk]
    simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap]
  exact congrArg CommRingCat.Hom.hom h

set_option backward.isDefEq.respectTransparency false in
/-- The actual projective Euler quotient is finite locally free of rank
two. The degree comes from the previously proved invariant-field
extension; dominance, properness and normality are carried by the
category of normal projective curves. -/
theorem eulerGlobalQuotient_finiteLocallyFree_rank_two (hx : xi ≠ 0) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (eulerGlobalQuotient K xi k hx).hom.hom.left 2 := by
  let X := eulerProjectiveCurve K xi NN NNpos
  let Y := dicksonProjectiveModel K xi k hx
  let f : X ⟶ Y := eulerGlobalQuotient K xi k hx
  let q := f.hom.hom.left
  letI : IsCurve K X.obj.obj.hom := X.property.1
  letI : IsCurve K Y.obj.obj.hom := Y.property.1
  letI : IsProper X.obj.obj.hom :=
    isProper_of_isProjectiveMorphism _ X.property.2.1
  letI : IsProper Y.obj.obj.hom :=
    isProper_of_isProjectiveMorphism _ Y.property.2.1
  letI : IsNormal Y.obj.obj.left := Y.property.2.2
  letI : IsDominant q := f.hom.property
  have hq : q ≫ Y.obj.obj.hom = X.obj.obj.hom := Over.w f.hom.hom
  letI : LocallyOfFiniteType q :=
    locallyOfFiniteType_of_isCurve_comp K X.obj.obj.hom Y.obj.obj.hom q hq
  -- Nonconstancy only needs the curve and finite-type hypotheses;
  -- the Riemann--Hurwitz wrapper unnecessarily requires smoothness.
  have hnc : ¬ ∃ y : Y.obj.obj.left, ∀ x : X.obj.obj.left, q.base x = y := by
    rintro ⟨y, hy⟩
    letI : LocallyOfFiniteType X.obj.obj.hom := ‹IsProper X.obj.obj.hom›.toLocallyOfFiniteType
    letI : JacobsonSpace X.obj.obj.left := LocallyOfFiniteType.jacobsonSpace X.obj.obj.hom
    letI : JacobsonSpace Y.obj.obj.left := LocallyOfFiniteType.jacobsonSpace Y.obj.obj.hom
    obtain ⟨x₀, -, hx₀⟩ := nonempty_inter_closedPoints
      (X := X.obj.obj.left) (Z := Set.univ) Set.univ_nonempty isClosed_univ.isLocallyClosed
    have hcl : IsClosed ({q x₀} : Set Y.obj.obj.left) :=
      q.closedPoints_subset_preimage_closedPoints hx₀
    have hη : q (genericPoint X.obj.obj.left) = genericPoint Y.obj.obj.left :=
      map_genericPoint_of_isDominant q
    have hy₀ : q x₀ = genericPoint Y.obj.obj.left :=
      (hy x₀).trans ((hy (genericPoint X.obj.obj.left)).symm.trans hη)
    rw [hy₀] at hcl
    have hone : topologicalKrullDim
        (closure ({genericPoint (Y.obj.obj.left : Type u)} : Set Y.obj.obj.left)) = 1 :=
      (Stacks.AlgebraicGeometry.ComponentDegrees.mem_genericPointsOne_iff.mp
        (Stacks.AlgebraicGeometry.ComponentDegrees.genericPoint_self_mem_genericPointsOne
          Y.obj.obj.left (IsCurve.topologicalKrullDim_eq_one (f := Y.obj.obj.hom)))).2
    rw [hcl.closure_eq] at hone
    have : Subsingleton ({genericPoint (Y.obj.obj.left : Type u)} : Set Y.obj.obj.left) :=
      Set.subsingleton_singleton.coe_sort
    have : DiscreteTopology ({genericPoint (Y.obj.obj.left : Type u)} : Set Y.obj.obj.left) :=
      ⟨Subsingleton.elim _ _⟩
    have hzero : topologicalKrullDim ({genericPoint (Y.obj.obj.left : Type u)} : Set Y.obj.obj.left) ≤ 0 :=
      topologicalKrullDim_zero_of_discreteTopology _
    rw [hone] at hzero
    norm_num at hzero
  let V := ((normalProjectiveCurveToCurve K).obj X).obj
  let W := ((normalProjectiveCurveToCurve K).obj Y).obj
  let g : V.Hom W := ((normalProjectiveCurveToCurve K).map f).hom
  have he : (fieldHomOfRationalMap V W g).toRingHom = dominantFunctionFieldMap q :=
    actualRationalMap_fieldHom_eq K V W g q rfl
  have hfin : (letI : Algebra W.toScheme.functionField V.toScheme.functionField :=
      (fieldHomOfRationalMap V W g).toRingHom.toAlgebra
      Module.finrank W.toScheme.functionField V.toScheme.functionField = 2) := by
    exact eulerGlobalQuotient_field_finrank K xi k hx
  rw [he] at hfin
  letI : Algebra Y.obj.obj.left.functionField X.obj.obj.left.functionField :=
    (dominantFunctionFieldMap q).toAlgebra
  have hdegree : degreeOver q = 2 := (degreeOver_eq_finrank q rfl).trans hfin
  have hrank := isFiniteLocallyFreeOfRank_degreeOver_of_not_constant
    X.obj.obj.hom Y.obj.obj.hom q hq hnc
  change Stacks.Morphisms.IsFiniteLocallyFreeOfRank q (degreeOver q) at hrank
  rw [hdegree] at hrank
  exact hrank

theorem eulerGlobalQuotient_invariant (hx : xi ≠ 0) :
    eulerInvolutionCurveMap K xi NN NNpos hx ≫ eulerGlobalQuotient K xi k hx =
      eulerGlobalQuotient K xi k hx := by
  have h : dicksonFieldInclusion K xi k hx ≫
      eulerFieldHom K xi NN NN NNpos NNpos (inversionHom K xi NN hx) =
        dicksonFieldInclusion K xi k hx := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    exact dicksonInvariantField_inclusion_fixed K xi k hx
  have hop : (eulerFieldHom K xi NN NN NNpos NNpos (inversionHom K xi NN hx)).op ≫
      (dicksonFieldInclusion K xi k hx).op = (dicksonFieldInclusion K xi k hx).op :=
    congrArg (fun f => Quiver.Hom.op f) h
  unfold eulerInvolutionCurveMap eulerCurveHom eulerGlobalQuotient
    eulerProjectiveCurve dicksonProjectiveModel
  rw [← Functor.map_comp, hop]

/-- Every invariant map in the opposite field category factors uniquely
through the inclusion of the two Dickson generators. -/
theorem dicksonFieldInclusion_universal (hx : xi ≠ 0)
    (Y : (FinitelyGeneratedFieldExtensionTrdegOne K)ᵒᵖ)
    (f : Opposite.op (eulerFieldObject K xi NN NNpos) ⟶ Y)
    (hf : (eulerFieldHom K xi NN NN NNpos NNpos (inversionHom K xi NN hx)).op ≫ f = f) :
    ∃! g : Opposite.op (dicksonFieldObject K xi k hx) ⟶ Y,
      (dicksonFieldInclusion K xi k hx).op ≫ g = f := by
  let a : Y.unop.obj.obj →ₐ[K] EulerField K xi NN := f.unop.hom.hom.hom
  have h : (inversionHom K xi NN hx).comp a = a :=
    congrArg (fun t : Opposite.op (eulerFieldObject K xi NN NNpos) ⟶ Y =>
      t.unop.hom.hom.hom) hf
  have mem (x : Y.unop.obj.obj) : a x ∈ DD :=
    ((actual_euler_fixed_field K xi k hx).2.1 (a x)).mp (DFunLike.congr_fun h x)
  let b : Y.unop.obj.obj →ₐ[K] DD :=
    a.codRestrict (dicksonInvariantField K xi k).toSubalgebra mem
  let g : Y.unop ⟶ dicksonFieldObject K xi k hx :=
    ObjectProperty.homMk (ObjectProperty.homMk (CommAlgCat.ofHom b))
  refine ⟨g.op,?_,?_⟩
  · apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl
  · intro t ht
    have ht' := congrArg (fun z : Opposite.op (eulerFieldObject K xi NN NNpos) ⟶ Y =>
      z.unop.hom.hom.hom) ht
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change t.unop.hom.hom.hom x = b x
    apply Subtype.ext
    exact DFunLike.congr_fun ht' x

/-- The global quotient satisfies the universal property for dominant
maps to arbitrary normal projective curves over the base field. -/
theorem eulerGlobalQuotient_universal (hx : xi ≠ 0)
    (Z : NormalProjectiveCurve K) (f : eulerProjectiveCurve K xi NN NNpos ⟶ Z)
    (hf : eulerInvolutionCurveMap K xi NN NNpos hx ≫ f = f) :
    ∃! g : dicksonProjectiveModel K xi k hx ⟶ Z, eulerGlobalQuotient K xi k hx ≫ g = f :=
  quotient_universal_transport (eulerProjectiveEquiv K).symm
    (eulerFieldHom K xi NN NN NNpos NNpos (inversionHom K xi NN hx)).op
    (dicksonFieldInclusion K xi k hx).op (dicksonFieldInclusion_universal K xi k hx) Z f hf

end
end PaperIIExternal.NormalizedEuler
#print axioms PaperIIExternal.NormalizedEuler.dicksonFieldObject
#print axioms PaperIIExternal.NormalizedEuler.dicksonProjectiveModel
#print axioms PaperIIExternal.NormalizedEuler.dicksonFieldInclusion
#print axioms PaperIIExternal.NormalizedEuler.eulerGlobalQuotient
#print axioms PaperIIExternal.NormalizedEuler.dicksonModelFieldIso
#print axioms PaperIIExternal.NormalizedEuler.eulerGlobalQuotient_pullback
#print axioms PaperIIExternal.NormalizedEuler.eulerGlobalQuotient_invariant
#print axioms PaperIIExternal.NormalizedEuler.dicksonFieldInclusion_universal
#print axioms PaperIIExternal.NormalizedEuler.eulerGlobalQuotient_universal
#print axioms PaperIIExternal.NormalizedEuler.oppositeFieldIsoRingEquiv
#print axioms PaperIIExternal.NormalizedEuler.eulerGlobalQuotient_field_finrank

#print axioms PaperIIExternal.NormalizedEuler.actualRationalMap_fieldHom_eq
#print axioms PaperIIExternal.NormalizedEuler.eulerGlobalQuotient_finiteLocallyFree_rank_two
