import Prop15GlobalQuotient
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange
import Prop15AffineFractions
import Prop15AllOdd
import PaperIIClean.ActualOldDenominatorOverBase

/-! Proposition 15. Identify the normal projective model of the fixed
field with the two-chart Dickson curve over the ground field and
transport the universal property for dominant maps. -/

open CategoryTheory AlgebraicGeometry
open PaperIIClean PaperIIClean.Manuscript.ToricGeometry
open PaperIIExternal.NormalizedEuler

namespace PaperIIExternal.QuotientCoordinates
noncomputable section
universe u
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (L : Type u) [Field L]

/-- The field functor uses stalks. Its scalar map agrees with the
germ of the pullback of global sections along the structure map. -/
theorem projective_iso_of_structural_field
    (X : NormalProjectiveCurve L) (D : FinitelyGeneratedFieldExtensionTrdegOne L)
    (h : let V := ((normalProjectiveCurveToCurve L).obj X).obj
         letI : Nonempty (⊤ : V.toScheme.Opens) := ⟨⟨genericPoint V.toScheme, trivial⟩⟩
         letI : Algebra L V.toScheme.functionField :=
           ((V.toScheme.germToFunctionField ⊤).hom.comp
             (structuralCoefficient V.structureMap)).toAlgebra
         Nonempty (V.toScheme.functionField ≃ₐ[L] D.obj.obj)) :
    Nonempty ((eulerProjectiveEquiv L).inverse.obj (Opposite.op D) ≅ X) := by
  let V := ((normalProjectiveCurveToCurve L).obj X).obj
  letI : Nonempty (⊤ : V.toScheme.Opens) := ⟨⟨genericPoint V.toScheme, trivial⟩⟩
  -- Extract the underlying ring isomorphism in a separate local
  -- scalar context. The functor uses the stalk action outside it.
  have ringIso : ∃ e : V.toScheme.functionField ≃+* D.obj.obj, ∀ c : L,
      e (V.toScheme.germToFunctionField ⊤ (structuralCoefficient V.structureMap c)) =
        algebraMap L D.obj.obj c := by
    letI : Algebra L V.toScheme.functionField :=
      ((V.toScheme.germToFunctionField ⊤).hom.comp
        (structuralCoefficient V.structureMap)).toAlgebra
    obtain ⟨u⟩ := h
    exact ⟨u.toRingEquiv, fun c => u.commutes c⟩
  obtain ⟨e,ec⟩ := ringIso
  let a : V.toScheme.functionField ≃ₐ[L] D.obj.obj :=
    AlgEquiv.ofRingEquiv (R := L) (f := e) (by
      intro c
      change e (functionFieldAlgebraMap V c) = algebraMap L D.obj.obj c
      rw [functionFieldAlgebraMap_eq_germToFunctionField V]
      exact ec c)
  have b : functionFieldObject V ≅ D.obj :=
    ObjectProperty.isoMk (fun A : CommAlgCat L ↦ IsField A ∧ Algebra.EssFiniteType L A)
      (CommAlgCat.isoMk a)
  have d : ((eulerProjectiveEquiv L).functor.obj X).unop ≅ D :=
    ObjectProperty.isoMk (HasTrdegOne L) b
  exact ⟨(eulerProjectiveEquiv L).functor.preimageIso
    ((eulerProjectiveEquiv L).counitIso.app (Opposite.op D) ≪≫ d.op)⟩

variable [CharZero L]

/-- The actual glued scheme, with the structure map used in the
genus calculation, as an object of the curve category. -/
def gluedDicksonProjective (N g : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    NormalProjectiveCurve L := by
  let X := gluedQuotientCurve L N g xi hd
  let s := gluedCurveStructure L N g xi hd
  letI : IsIntegral X := glued_curve_integral L N g xi hd hs
  letI : IsProper s := glued_curve_absolute_proper L N g xi hd
  letI : Smooth s := glued_curve_smooth L N g xi hd hs
  letI : IsVariety L s := {}
  letI : IsCurve L s := { topologicalKrullDim_eq_one := dickson_curve_dimension L N g xi hd hs }
  exact ⟨⟨Over.mk s⟩, ⟨‹IsCurve L s›, isProjectiveMorphism_of_isProper_of_isCurve L s,
    isNormal_of_smooth_over_field s⟩⟩

/-- The smooth glued model realizes the invariant field over L. -/
theorem dickson_projective_model_iso (xi : ℚ) (k g : ℕ)
    [Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1)))]
    (hxi : (xi : L) ≠ 0)
    (hd : (PaperIIClean.Module42.manuscriptBranch L (2*k+1) xi).natDegree = 2*g+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L (2*k+1) xi).Separable) :
    Nonempty (dicksonProjectiveModel L (xi : L) k hxi ≅
      gluedDicksonProjective L (2*k+1) g xi hd hs) := by
  apply projective_iso_of_structural_field L
    (gluedDicksonProjective L (2*k+1) g xi hd hs) (dicksonFieldObject L (xi : L) k hxi)
  obtain ⟨e, _, _⟩ := glued_dickson_function_field_iso L xi k g hd hxi hs
  exact ⟨e⟩

/-- Transport existence and uniqueness to the identified target. -/
theorem transport_quotient_target {C : Type*} [Category C] {X Y D : C}
    (s : X ⟶ X) (q : X ⟶ Y) (e : Y ≅ D) (fixed : s ≫ q = q)
    (desc : ∀ (Z : C) (f : X ⟶ Z), s ≫ f = f → ∃! g : Y ⟶ Z, q ≫ g = f) :
    s ≫ (q ≫ e.hom) = q ≫ e.hom ∧
    ∀ (Z : C) (f : X ⟶ Z), s ≫ f = f → ∃! g : D ⟶ Z, (q ≫ e.hom) ≫ g = f := by
  refine ⟨by rw [← Category.assoc, fixed], ?_⟩
  intro Z f hf
  obtain ⟨b, hb, uniq⟩ := desc Z f hf
  refine ⟨e.inv ≫ b, ?_, ?_⟩
  · change (q ≫ e.hom) ≫ (e.inv ≫ b) = f
    rw [Category.assoc, ← Category.assoc e.hom, Iso.hom_inv_id, Category.id_comp, hb]
  · intro g hg
    change (q ≫ e.hom) ≫ g = f at hg
    change g = e.inv ≫ b
    rw [Category.assoc] at hg
    have eq := uniq (e.hom ≫ g) hg
    rw [← eq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Transport degree by the cartesian square with the identity on
the source and the inverse model isomorphism on the targets. -/
theorem transport_quotient_rank {X Y D : NormalProjectiveCurve L} (q : X ⟶ Y)
    (e : Y ≅ D) (d : ℕ)
    (h : Stacks.Morphisms.IsFiniteLocallyFreeOfRank q.hom.hom.left d) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (q ≫ e.hom).hom.hom.left d := by
  let a : Y.obj.obj.left ≅ D.obj.obj.left :=
    { hom := e.hom.hom.hom.left
      inv := e.inv.hom.hom.left
      hom_inv_id := congrArg (fun f : Y ⟶ Y => f.hom.hom.left) e.hom_inv_id
      inv_hom_id := congrArg (fun f : D ⟶ D => f.hom.hom.left) e.inv_hom_id }
  letI : IsIso a.inv := ⟨⟨a.hom, a.inv_hom_id, a.hom_inv_id⟩⟩
  let f := q.hom.hom.left
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d := h
  have sq : CommSq (f ≫ a.hom) (𝟙 _) a.inv f :=
    ⟨by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]⟩
  change Stacks.Morphisms.IsFiniteLocallyFreeOfRank (f ≫ a.hom) d
  exact Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
    (IsPullback.of_vert_isIso sq).flip

/-- All odd levels. The degree and separability conditions are
discharged for nonsingular rational specializations. -/
theorem odd_glued_quotient (k : ℕ) (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1) :
    let ho : Odd (2*k+1) := ⟨k,rfl⟩
    let hd := dickson_odd_branch_degree L (2*k+1) xi ho
    let hs := dickson_branch_separable_nonsingular L (2*k+1) (by omega) xi h0 h1
    letI : Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1))) :=
      ⟨odd_kummer_irreducible L (xi : L) (2*k+1) ho⟩
    let hx : (xi : L) ≠ 0 := by exact_mod_cast h0
    let X := eulerProjectiveCurve L (xi : L) (2*k+1) (Nat.succ_ne_zero (2*k))
    let Y := gluedDicksonProjective L (2*k+1) ((2*k+1-1)/2) xi hd hs
    let s := eulerInvolutionCurveMap L (xi : L) (2*k+1) (Nat.succ_ne_zero (2*k)) hx
    oddQuotientModel L (2*k+1) ho xi h0 h1 ∧
      ∃ q : X ⟶ Y, Stacks.Morphisms.IsFiniteLocallyFreeOfRank q.hom.hom.left 2 ∧
        s ≫ q = q ∧
        ∀ (Z : NormalProjectiveCurve L) (f : X ⟶ Z),
          s ≫ f = f → ∃! b : Y ⟶ Z, q ≫ b = f := by
  have ho : Odd (2*k+1) := ⟨k,rfl⟩
  have hd := dickson_odd_branch_degree L (2*k+1) xi ho
  have hs := dickson_branch_separable_nonsingular L (2*k+1) (by omega) xi h0 h1
  letI : Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1))) :=
    ⟨odd_kummer_irreducible L (xi : L) (2*k+1) ho⟩
  have hx : (xi : L) ≠ 0 := by exact_mod_cast h0
  obtain ⟨e⟩ := dickson_projective_model_iso L xi k ((2*k+1-1)/2) hx hd hs
  exact ⟨all_odd_models L (2*k+1) ho xi h0 h1,
    eulerGlobalQuotient L (xi : L) k hx ≫ e.hom,
    transport_quotient_rank L (eulerGlobalQuotient L (xi : L) k hx) e 2
      (eulerGlobalQuotient_finiteLocallyFree_rank_two L (xi : L) k hx),
    transport_quotient_target
      (eulerInvolutionCurveMap L (xi : L) (2*k+1) (Nat.succ_ne_zero (2*k)) hx)
      (eulerGlobalQuotient L (xi : L) k hx) e
      (eulerGlobalQuotient_invariant L (xi : L) k hx)
      (eulerGlobalQuotient_universal L (xi : L) k hx)⟩

end
end PaperIIExternal.QuotientCoordinates

#print axioms PaperIIExternal.QuotientCoordinates.projective_iso_of_structural_field
#print axioms PaperIIExternal.QuotientCoordinates.gluedDicksonProjective
#print axioms PaperIIExternal.QuotientCoordinates.dickson_projective_model_iso
#print axioms PaperIIExternal.QuotientCoordinates.transport_quotient_target
#print axioms PaperIIExternal.QuotientCoordinates.transport_quotient_rank
#print axioms PaperIIExternal.QuotientCoordinates.odd_glued_quotient
