import ActualEulerProjectiveModel
import Prop15InvariantField

/-! The global degree-two quotient with target the normal projective
model of the Dickson fixed field. Comparison with the separately
glued model, and transport to its Picard functor, are separate steps. -/
namespace PaperIIExternal.NormalizedEuler
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u
set_option maxHeartbeats 8000000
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
  rw [← Functor.map_comp, hop]

end
end PaperIIExternal.NormalizedEuler
#print axioms PaperIIExternal.NormalizedEuler.dicksonFieldObject
#print axioms PaperIIExternal.NormalizedEuler.dicksonProjectiveModel
#print axioms PaperIIExternal.NormalizedEuler.dicksonFieldInclusion
#print axioms PaperIIExternal.NormalizedEuler.eulerGlobalQuotient
#print axioms PaperIIExternal.NormalizedEuler.dicksonModelFieldIso
#print axioms PaperIIExternal.NormalizedEuler.eulerGlobalQuotient_pullback
#print axioms PaperIIExternal.NormalizedEuler.eulerGlobalQuotient_invariant
