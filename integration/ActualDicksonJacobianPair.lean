import ActualDicksonJacobianConstruction

namespace PaperIIExternal.ActualRank
open PaperIIExternal.RelativeNorm
open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group

section Old
variable (L : Type u) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
variable (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
variable (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)
local notation "sX" => gluedCurveStructure L (n*(2*k+1)) g xi hd
local notation "sY" => gluedCurveStructure L n h xi he
local notation "JX" => actualDicksonJacobian L (n*(2*k+1)) g xi hd hs
local notation "JY" => actualDicksonJacobian L n h xi he ht
local notation "q" => actualOldDenominatorMorphism L n k g h xi hd he hs
local notation "hq" => actual_old_denominator_over_base L n k g h xi hd he hs
local notation "σX" => curveBranchBasePoint L (n*(2*k+1)) g xi hd
local notation "σY" => curveBranchBasePoint L n h xi he
local notation "hσX" => curve_branch_base_point_section L (n*(2*k+1)) g xi hd
local notation "hσY" => curve_branch_base_point_section L n h xi he

#check @jacobianNormPullbackPair

/-- Specialize the checked package once. Supply both schemes, curve
instances, rank instance and the positive degree proof explicitly; this
avoids instance search and general arithmetic tactics on the large
dependent expressions describing the actual glued curves. -/
set_option diagnostics true in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def actualDicksonJacobianMapPair :=
  @jacobianNormPullbackPair L
    (inferInstance : Field L)
    (gluedQuotientCurve L (n*(2*k+1)) g xi hd)
    (gluedQuotientCurve L n h xi he)
    sX sY
    (dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs)
    (dickson_smooth_projective_curve L n h xi he ht)
    JX JY σX hσX
    (inferInstance : CharZero L)
    q hq (2*k+1)
    (actual_old_denominator_rank L n k g h xi hd he hs ht)
    (Nat.zero_lt_succ (2*k)) σY hσY

#print axioms PaperIIExternal.ActualRank.actualDicksonJacobianMapPair


end Old
end
end PaperIIExternal.ActualRank
