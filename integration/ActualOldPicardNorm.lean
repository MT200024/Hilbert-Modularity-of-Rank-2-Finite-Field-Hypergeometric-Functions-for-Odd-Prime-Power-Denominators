import ActualOldDenominatorRank
import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackPower

/-! The absolute norm is verified only after the actual rank proof. -/
open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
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

include hs ht

/-- Absolute norm on the actual Dickson model, with no rank hypothesis. -/
def actual_old_picard_norm :
    Scheme.picardGroup Xn →+ Scheme.picardGroup Yn := by
  letI := actual_old_denominator_isFinite L n k g h xi hd he hs
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact (Stacks.Divisors.normPicardData q (2*k+1)
    (Stacks.Norm.finiteLocallyFreeNormOfRank q (2*k+1) (by omega)).val).picardMap

theorem actual_old_picard_norm_pullback :
    Stacks.Divisors.HasNormPullbackPower q (2*k+1)
      (actual_old_picard_norm L n k g h xi hd he hs ht) := by
  letI := actual_old_denominator_isFinite L n k g h xi hd he hs
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact Stacks.Divisors.hasNormPullbackPower_normPicardData q (2*k+1)
    (Stacks.Norm.finiteLocallyFreeNormOfRank q (2*k+1) (by omega)).val

end
end PaperIIExternal.ActualRank
#print axioms PaperIIExternal.ActualRank.actual_old_picard_norm
#print axioms PaperIIExternal.ActualRank.actual_old_picard_norm_pullback
