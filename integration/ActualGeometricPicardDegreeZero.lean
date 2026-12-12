import ActualRelativeOldPicardNorm
import PicardNormFieldExtension
import StacksFrontier.AlgebraicGeometry.Picard.AbelMapFibreEuler
import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.PicardOfCurve

/-! Geometric field points of the actual old-denominator Dickson curves.
Derive the fibre geometry from the actual smooth proper models and their
rational sections. Use the verified canonical norm and pullback, not an
assumed degree formula. The restriction of the sheafified relative Picard
functor and arbitrary residue-field descent remain subsequent obligations. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open Stacks.SheafOfModules PaperIIClean.Manuscript.ToricGeometry
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u

abbrev fieldSpecMap (L K : Type u) [Field L] [Field K] [Algebra L K] :
    Spec (.of K) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom (algebraMap L K))

set_option maxHeartbeats 4000000 in
theorem fieldChange_isCurve {L K : Type u} [Field L] [Field K] [Algebra L K]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of L))
    [IsCurve L s] [GeometricallyIrreducible s] [Smooth s] [IsProper s] :
    IsCurve K (pullback.snd s (fieldSpecMap L K)) := by
  let t := fieldSpecMap L K
  have hp : IsPullback (pullback.fst s t) (pullback.snd s t) s t :=
    IsPullback.of_hasPullback s t
  letI : IsProper (pullback.snd s t) :=
    Stacks.AbelMap.isProper_of_isPullback s _ _ hp
  letI : IsIntegral (pullback s t) :=
    Stacks.AbelMap.isIntegral_of_isPullback s _ _ hp
  letI : IsVariety K (pullback.snd s t) := {}
  exact { topologicalKrullDim_eq_one :=
    Stacks.AbelMap.topologicalKrullDim_eq_one_of_isPullback s _ _ hp }

set_option maxHeartbeats 4000000 in
def fieldChangeDegree {L K : Type u} [Field L] [Field K] [Algebra L K]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of L)) [IsProper s]
    (hX : topologicalKrullDim X ≤ 1) :
    (pullback s (fieldSpecMap L K)).picardGroup →+ ℤ := by
  let t := fieldSpecMap L K
  have hp : IsPullback (pullback.fst s t) (pullback.snd s t) s t :=
    IsPullback.of_hasPullback s t
  letI : IsProper (pullback.snd s t) :=
    Stacks.AbelMap.isProper_of_isPullback s _ _ hp
  have hdim : topologicalKrullDim ↥(pullback s t) ≤ 1 :=
    (topologicalKrullDim_baseChange L K _ _ s hp).le.trans hX
  exact Stacks.Picard.picardDegree (pullback.snd s t) hdim

set_option maxHeartbeats 6000000 in
theorem fieldChange_hom_degreeZero
    {L K : Type u} [Field L] [Field K] [Algebra L K]
    [CharZero K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
    [IsCurve L sX] [GeometricallyIrreducible sX] [Smooth sX]
    [IsProper sX] [IsProper sY]
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (F : (pullback sX (fieldSpecMap L K)).picardGroup →+
      (pullback sY (fieldSpecMap L K)).picardGroup)
    (c : (pullback sX (fieldSpecMap L K)).picardGroup)
    (hc : fieldChangeDegree (K := K) sX hX c = 0) :
    fieldChangeDegree (K := K) sY hY (F c) = 0 := by
  let t := fieldSpecMap L K
  have hx : IsPullback (pullback.fst sX t) (pullback.snd sX t) sX t :=
    IsPullback.of_hasPullback sX t
  have hy : IsPullback (pullback.fst sY t) (pullback.snd sY t) sY t :=
    IsPullback.of_hasPullback sY t
  letI : IsProper (pullback.snd sX t) :=
    Stacks.AbelMap.isProper_of_isPullback sX _ _ hx
  letI : IsProper (pullback.snd sY t) :=
    Stacks.AbelMap.isProper_of_isPullback sY _ _ hy
  letI : IsCurve K (pullback.snd sX t) := fieldChange_isCurve sX
  letI : SmoothOfRelativeDimension 1 (pullback.snd sX t) :=
    Stacks.AbelMap.smoothOfRelativeDimension_one_of_isPullback sX _ _ hx
  letI : Smooth (pullback.snd sX t) :=
    SmoothOfRelativeDimension.smooth 1 _
  have hx' : topologicalKrullDim ↥(pullback sX t) ≤ 1 :=
    (topologicalKrullDim_baseChange L K _ _ sX hx).le.trans hX
  have hy' : topologicalKrullDim ↥(pullback sY t) ≤ 1 :=
    (topologicalKrullDim_baseChange L K _ _ sY hy).le.trans hY
  change Stacks.Picard.picardDegree (pullback.snd sY t) hy' (F c) = 0
  change Stacks.Picard.picardDegree (pullback.snd sX t) hx' c = 0 at hc
  exact picard_hom_preserves_degreeZero_algClosed
    (pullback.snd sX t) (pullback.snd sY t) hx' hy' F c hc

end
end PaperIIExternal.RelativeNorm

namespace PaperIIExternal.ActualRank
open PaperIIExternal.RelativeNorm
noncomputable section
universe u

set_option maxHeartbeats 6000000 in
theorem actual_dickson_geometric_curve
    (L : Type u) [Field L] [CharZero L] (N g : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    IsCurve L (gluedCurveStructure L N g xi hd) ∧
      GeometricallyIrreducible (gluedCurveStructure L N g xi hd) := by
  let s := gluedCurveStructure L N g xi hd
  letI : IsIntegral (gluedQuotientCurve L N g xi hd) :=
    glued_curve_integral L N g xi hd hs
  letI : IsProper s := glued_curve_absolute_proper L N g xi hd
  letI : Smooth s := glued_curve_smooth L N g xi hd hs
  letI : IsVariety L s := {}
  letI : IsCurve L s := { topologicalKrullDim_eq_one :=
    actual_dickson_curve_dimension_for_old_map L xi N g hd hs }
  exact ⟨inferInstance,
    Stacks.RigidifiedPicard.geometricallyIrreducible_of_isCurve_of_section
      L s (curveBranchBasePoint L N g xi hd)
      (curve_branch_base_point_section L N g xi hd)⟩

set_option maxHeartbeats 4000000 in
def actualDicksonFieldDegree
    (L K : Type u) [Field L] [Field K] [Algebra L K] [CharZero L]
    (N g : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    (pullback (gluedCurveStructure L N g xi hd) (fieldSpecMap L K)).picardGroup →+ ℤ := by
  letI := glued_curve_absolute_proper L N g xi hd
  exact fieldChangeDegree (K := K) (gluedCurveStructure L N g xi hd)
    (actual_dickson_curve_dimension_for_old_map L xi N g hd hs).le

set_option maxHeartbeats 8000000 in
theorem actual_geometric_norm_pullback_degreeZero
    (L K : Type u) [Field L] [Field K] [Algebra L K]
    [CharZero L] [CharZero K] [IsAlgClosed K]
    (n k g h : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
    (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
    (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable) :
    (∀ c, actualDicksonFieldDegree L K (n*(2*k+1)) g xi hd hs c = 0 →
      actualDicksonFieldDegree L K n h xi he ht
        (actualOldBaseChangePicardNorm L n k g h xi hd he hs ht (fieldSpecMap L K) c) = 0) ∧
    (∀ c, actualDicksonFieldDegree L K n h xi he ht c = 0 →
      actualDicksonFieldDegree L K (n*(2*k+1)) g xi hd hs
        (pullbackPicardHom (actualOldBaseChangeMap L n k g h xi hd he hs (fieldSpecMap L K)) c) = 0) := by
  let sX := gluedCurveStructure L (n*(2*k+1)) g xi hd
  let sY := gluedCurveStructure L n h xi he
  letI : IsProper sX := glued_curve_absolute_proper L (n*(2*k+1)) g xi hd
  letI : IsProper sY := glued_curve_absolute_proper L n h xi he
  letI : Smooth sX := glued_curve_smooth L (n*(2*k+1)) g xi hd hs
  letI : Smooth sY := glued_curve_smooth L n h xi he ht
  letI : IsCurve L sX := (actual_dickson_geometric_curve L (n*(2*k+1)) g xi hd hs).1
  letI : IsCurve L sY := (actual_dickson_geometric_curve L n h xi he ht).1
  letI : GeometricallyIrreducible sX :=
    (actual_dickson_geometric_curve L (n*(2*k+1)) g xi hd hs).2
  letI : GeometricallyIrreducible sY :=
    (actual_dickson_geometric_curve L n h xi he ht).2
  have hx := (actual_dickson_curve_dimension_for_old_map L xi (n*(2*k+1)) g hd hs).le
  have hy := (actual_dickson_curve_dimension_for_old_map L xi n h he ht).le
  constructor
  · intro c hc
    exact fieldChange_hom_degreeZero sX sY hx hy
      (actualOldBaseChangePicardNorm L n k g h xi hd he hs ht (fieldSpecMap L K)) c hc
  · intro c hc
    exact fieldChange_hom_degreeZero sY sX hy hx
      (pullbackPicardHom (actualOldBaseChangeMap L n k g h xi hd he hs (fieldSpecMap L K))) c hc

end
end PaperIIExternal.ActualRank
#print axioms PaperIIExternal.RelativeNorm.fieldSpecMap
#print axioms PaperIIExternal.RelativeNorm.fieldChange_isCurve
#print axioms PaperIIExternal.RelativeNorm.fieldChangeDegree
#print axioms PaperIIExternal.RelativeNorm.fieldChange_hom_degreeZero
#print axioms PaperIIExternal.ActualRank.actual_dickson_geometric_curve
#print axioms PaperIIExternal.ActualRank.actualDicksonFieldDegree
#print axioms PaperIIExternal.ActualRank.actual_geometric_norm_pullback_degreeZero
