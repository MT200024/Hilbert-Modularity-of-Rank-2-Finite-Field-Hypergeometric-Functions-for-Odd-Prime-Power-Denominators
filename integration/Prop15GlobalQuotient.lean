import ActualEulerProjectiveModel
import Prop15InvariantField
import Mathlib.LinearAlgebra.Dimension.Finrank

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
