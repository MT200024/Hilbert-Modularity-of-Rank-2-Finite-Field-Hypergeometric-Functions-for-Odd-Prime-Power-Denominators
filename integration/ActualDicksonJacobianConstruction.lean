import ActualDicksonJacobianModel

/-! Exact specialization to the existing Dickson curve and chosen
Jacobian. The generic finite locally free rank hypothesis is discharged
by actual_old_denominator_rank, not postulated. -/
namespace PaperIIExternal.ActualRank
open PaperIIExternal.RelativeNorm
open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group

def actualDicksonJacobian
    (L : Type u) [Field L] [CharZero L] (N g : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    letI := dickson_smooth_projective_curve L N g xi hd hs
    Faltings.Jacobian L (gluedCurveStructure L N g xi hd) := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  exact dicksonJacobian L N g xi hd

#print axioms PaperIIExternal.ActualRank.actualDicksonJacobian

end
end PaperIIExternal.ActualRank
