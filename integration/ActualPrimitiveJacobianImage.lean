import ActualDicksonJacobianMaps
import PrimitiveJacobianProjector

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open Faltings PaperIIExternal.RelativeNorm PaperIIExternal.PrimitiveSubgroup
open scoped CategoryTheory.MonObj
namespace PaperIIExternal.PrimitiveJacobian
noncomputable section
universe u

section Dickson
open PaperIIExternal PaperIIExternal.ActualRank PaperIIClean.Manuscript.ToricGeometry
open Polynomial
attribute [local irreducible] gluedQuotientCurve gluedCurveStructure
  actualOldDenominatorMorphism actualDicksonJacobian curveBranchBasePoint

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

set_option diagnostics true in
set_option profiler true in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem actual_dickson_cleared_primitive_image :
    letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
    letI := dickson_smooth_projective_curve L n h xi he ht
    let G : Grp (Over (Spec (.of L))) := Grp.mk (JX).J
    let H : Grp (Over (Spec (.of L))) := Grp.mk (JY).J
    let f := clearedProjector G H
      (actualDicksonJacobianNorm L n k g h xi hd he hs ht)
      (actualDicksonJacobianPullback L n k g h xi hd he hs ht)
      ((2*k+1 : ℕ) : ℤ)
    ∃ B : ClosedSubgroupScheme G,
      ∃ e : imageObject G f ≅ B.carrier.X,
        imageInclusion G f = e.hom ≫ B.ι.hom.hom ∧
        IsAbelianVariety L B.carrier.X := by
  letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
  letI := dickson_smooth_projective_curve L n h xi he ht
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  have himage := jacobian_cleared_primitive_abelian_image sX sY q hq
    (2*k+1) (Nat.zero_lt_succ (2*k)) JX JY
    (curveBranchBasePoint L (n*(2*k+1)) g xi hd)
    (curve_branch_base_point_section L (n*(2*k+1)) g xi hd)
    (curveBranchBasePoint L n h xi he)
    (curve_branch_base_point_section L n h xi he)
  dsimp only [actualDicksonJacobianNorm, actualDicksonJacobianPullback,
    actualDicksonJacobianMapPair, actualDicksonJacobianPairAtCurves,
    jacobianNormPullbackPair]
  exact himage

end Dickson
end
end PaperIIExternal.PrimitiveJacobian

#print axioms PaperIIExternal.PrimitiveJacobian.actual_dickson_cleared_primitive_image
