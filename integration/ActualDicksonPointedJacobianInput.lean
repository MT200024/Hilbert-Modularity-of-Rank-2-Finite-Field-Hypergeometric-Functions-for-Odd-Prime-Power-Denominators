import ActualDicksonJacobianConstruction
import JacobianNormInput

open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
namespace PaperIIExternal.ActualRank
open PaperIIExternal.RelativeNorm
noncomputable section
universe u

-- The fields use the declared types of the actual curve and chosen Jacobian.
attribute [local irreducible] gluedQuotientCurve gluedCurveStructure
  actualDicksonJacobian curveBranchBasePoint

set_option diagnostics true in
set_option profiler true in
set_option maxHeartbeats 2000000 in
def actualDicksonPointedJacobianInput
    (L : Type u) [Field L] [CharZero L] (N g : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    PointedJacobianInput L where
  curve := gluedQuotientCurve L N g xi hd
  structuralMap := gluedCurveStructure L N g xi hd
  smoothCurve := dickson_smooth_projective_curve L N g xi hd hs
  jacobian := actualDicksonJacobian L N g xi hd hs
  point := curveBranchBasePoint L N g xi hd
  point_eq := curve_branch_base_point_section L N g xi hd

end
end PaperIIExternal.ActualRank

#print axioms PaperIIExternal.ActualRank.actualDicksonPointedJacobianInput
