import ActualDicksonJacobianNorm
import ActualDicksonJacobianPullback

namespace PaperIIExternal.ActualRank
open PaperIIExternal.RelativeNorm
open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group

-- Elaborate against the declared types of the actual geometric objects.
-- The kernel still checks every definitional equality; only elaborator
-- transparency is restricted here.
attribute [local irreducible] gluedQuotientCurve gluedCurveStructure
  actualOldDenominatorMorphism actualDicksonJacobian curveBranchBasePoint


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

set_option diagnostics true in
set_option profiler true in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem actual_dickson_jacobian_norm_pullback :
    letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
    letI := dickson_smooth_projective_curve L n h xi he ht
    letI := (JY).grpObj
    actualDicksonJacobianPullback L n k g h xi hd he hs ht ≫
      actualDicksonJacobianNorm L n k g h xi hd he hs ht =
        (𝟙 (JY).J) ^ ((2*k+1 : ℕ) : ℤ) := by
  dsimp only [actualDicksonJacobianPullback, actualDicksonJacobianNorm]
  exact (actualDicksonJacobianMapPair L n k g h xi hd he hs ht).property

#print axioms PaperIIExternal.ActualRank.actual_dickson_jacobian_norm_pullback

end Old
end
end PaperIIExternal.ActualRank

