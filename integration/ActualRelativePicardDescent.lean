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

variable (L : Type u) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
variable (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
variable (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)
local notation "A" => affineCoordinateRing L n xi
local notation "B" => affineCoordinateRing L (n*(2*k+1)) xi
local notation "Xn" => gluedQuotientCurve L (n*(2*k+1)) g xi hd
local notation "Yn" => gluedQuotientCurve L n h xi he
local notation "sX" => gluedCurveStructure L (n*(2*k+1)) g xi hd
local notation "sY" => gluedCurveStructure L n h xi he
local notation "i0" => curveAffineChartInclusion L (n*(2*k+1)) g xi hd
local notation "j0" => curveAffineChartInclusion L n h xi he
local notation "q" => actualOldDenominatorMorphism L n k g h xi hd he hs
local notation "a" => oldAffineCurveMap L n k xi

include hs


local notation "hq" => actual_old_denominator_over_base L n k g h xi hd he hs

include ht
variable (Site : BigFppfSite.{u}) (hx : Site.Contains Xn) (hy : Site.Contains Yn)
  (hb : Site.Contains (Spec (.of L)))
local notation "fx" => (ObjectProperty.homMk sX : Site.obj hx ⟶ Site.obj hb)
local notation "fy" => (ObjectProperty.homMk sY : Site.obj hy ⟶ Site.obj hb)

set_option maxHeartbeats 4000000 in
def actualRelativePicardNormPresheaf :
    picardAddPresheaf Site hx hb fx ⟶ picardAddPresheaf Site hy hb fy := by
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact relativePicardNormPresheaf Site hx hy hb fx fy q hq (2*k+1) (by omega)

set_option maxHeartbeats 4000000 in
def actualRelativePicardNorm :
    picardAddFunctor Site hx hb fx ⟶ picardAddFunctor Site hy hb fy := by
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact relativePicardNorm Site hx hy hb fx fy q hq (2*k+1) (by omega)

set_option maxHeartbeats 4000000 in
theorem actualRelativePicardNorm_unit :
    toPicardAddFunctor Site hx hb fx ≫
      actualRelativePicardNorm L n k g h xi hd he hs ht Site hx hy hb =
    actualRelativePicardNormPresheaf L n k g h xi hd he hs ht Site hx hy hb ≫
      toPicardAddFunctor Site hy hb fy := by
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact relativePicardNorm_unit Site hx hy hb fx fy q hq (2*k+1) (by omega)

end
end PaperIIExternal.ActualRank
#print axioms PaperIIExternal.ActualRank.actualRelativePicardNormPresheaf
#print axioms PaperIIExternal.ActualRank.actualRelativePicardNorm
#print axioms PaperIIExternal.ActualRank.actualRelativePicardNorm_unit
