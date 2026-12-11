import ActualRelativeOldPicardNorm
import RelativePicardNormDescent
import PicardNormDegreeZero

/-! Specialize the sheafified norm to the actual Dickson morphism on a
big fppf site containing the curves and base. No representability,
degree-zero preservation on arbitrary fibres, or isogeny claim is assumed. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open PaperIIClean.Manuscript.ToricGeometry
open Stacks.PicardFunctor PaperIIExternal.RelativeNorm
namespace PaperIIExternal.ActualRank
noncomputable section
universe u

/-! Explicit declaration binders retain the curve parameters in the
result type and in the chosen norm. No nested local notation is used in
the site membership types or in the natural transformations. -/

set_option maxHeartbeats 4000000 in
def actualRelativePicardNormPresheaf
    (L : Type u) [Field L] [CharZero L]
    (n k g h : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
    (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
    (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)
    (Site : BigFppfSite.{u})
    (hx : Site.Contains (gluedQuotientCurve L (n*(2*k+1)) g xi hd))
    (hy : Site.Contains (gluedQuotientCurve L n h xi he))
    (hb : Site.Contains (Spec (.of L))) :
    picardAddPresheaf Site hx hb
      (ObjectProperty.homMk (gluedCurveStructure L (n*(2*k+1)) g xi hd) : Site.obj hx ⟶ Site.obj hb) ⟶
    picardAddPresheaf Site hy hb
      (ObjectProperty.homMk (gluedCurveStructure L n h xi he) : Site.obj hy ⟶ Site.obj hb) := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (actualOldDenominatorMorphism L n k g h xi hd he hs) (2*k+1) :=
    actual_old_denominator_rank L n k g h xi hd he hs ht
  exact relativePicardNormPresheaf Site hx hy hb
    (ObjectProperty.homMk (gluedCurveStructure L (n*(2*k+1)) g xi hd) : Site.obj hx ⟶ Site.obj hb)
    (ObjectProperty.homMk (gluedCurveStructure L n h xi he) : Site.obj hy ⟶ Site.obj hb)
    (actualOldDenominatorMorphism L n k g h xi hd he hs)
    (actual_old_denominator_over_base L n k g h xi hd he hs) (2*k+1) (by omega)

set_option maxHeartbeats 4000000 in
def actualRelativePicardNorm
    (L : Type u) [Field L] [CharZero L]
    (n k g h : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
    (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
    (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)
    (Site : BigFppfSite.{u})
    (hx : Site.Contains (gluedQuotientCurve L (n*(2*k+1)) g xi hd))
    (hy : Site.Contains (gluedQuotientCurve L n h xi he))
    (hb : Site.Contains (Spec (.of L))) :
    picardAddFunctor Site hx hb
      (ObjectProperty.homMk (gluedCurveStructure L (n*(2*k+1)) g xi hd) : Site.obj hx ⟶ Site.obj hb) ⟶
    picardAddFunctor Site hy hb
      (ObjectProperty.homMk (gluedCurveStructure L n h xi he) : Site.obj hy ⟶ Site.obj hb) := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (actualOldDenominatorMorphism L n k g h xi hd he hs) (2*k+1) :=
    actual_old_denominator_rank L n k g h xi hd he hs ht
  exact relativePicardNorm Site hx hy hb
    (ObjectProperty.homMk (gluedCurveStructure L (n*(2*k+1)) g xi hd) : Site.obj hx ⟶ Site.obj hb)
    (ObjectProperty.homMk (gluedCurveStructure L n h xi he) : Site.obj hy ⟶ Site.obj hb)
    (actualOldDenominatorMorphism L n k g h xi hd he hs)
    (actual_old_denominator_over_base L n k g h xi hd he hs) (2*k+1) (by omega)

set_option maxHeartbeats 4000000 in
theorem actualRelativePicardNorm_unit
    (L : Type u) [Field L] [CharZero L]
    (n k g h : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
    (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
    (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)
    (Site : BigFppfSite.{u})
    (hx : Site.Contains (gluedQuotientCurve L (n*(2*k+1)) g xi hd))
    (hy : Site.Contains (gluedQuotientCurve L n h xi he))
    (hb : Site.Contains (Spec (.of L))) :
    toPicardAddFunctor Site hx hb
      (ObjectProperty.homMk (gluedCurveStructure L (n*(2*k+1)) g xi hd) : Site.obj hx ⟶ Site.obj hb) ≫
      actualRelativePicardNorm L n k g h xi hd he hs ht Site hx hy hb =
    actualRelativePicardNormPresheaf L n k g h xi hd he hs ht Site hx hy hb ≫
      toPicardAddFunctor Site hy hb
        (ObjectProperty.homMk (gluedCurveStructure L n h xi he) : Site.obj hy ⟶ Site.obj hb) := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (actualOldDenominatorMorphism L n k g h xi hd he hs) (2*k+1) :=
    actual_old_denominator_rank L n k g h xi hd he hs ht
  exact relativePicardNorm_unit Site hx hy hb
    (ObjectProperty.homMk (gluedCurveStructure L (n*(2*k+1)) g xi hd) : Site.obj hx ⟶ Site.obj hb)
    (ObjectProperty.homMk (gluedCurveStructure L n h xi he) : Site.obj hy ⟶ Site.obj hb)
    (actualOldDenominatorMorphism L n k g h xi hd he hs)
    (actual_old_denominator_over_base L n k g h xi hd he hs) (2*k+1) (by omega)

end
end PaperIIExternal.ActualRank
#print axioms PaperIIExternal.ActualRank.actualRelativePicardNormPresheaf
#print axioms PaperIIExternal.ActualRank.actualRelativePicardNorm
#print axioms PaperIIExternal.ActualRank.actualRelativePicardNorm_unit
