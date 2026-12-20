import ActualDicksonJacobianNorm
import ActualDicksonJacobianPullback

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

attribute [local irreducible] actualDicksonNormInput

set_option diagnostics true in
set_option maxHeartbeats 2000000 in
theorem actual_dickson_jacobian_norm_pullback :
    let a := actualDicksonNormInput L n k g h xi hd he hs ht
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.target.jacobian.grpObj
    actualDicksonJacobianPullback L n k g h xi hd he hs ht ≫
      actualDicksonJacobianNorm L n k g h xi hd he hs ht =
        (𝟙 a.target.jacobian.J) ^ (a.degree : ℤ) := by
  dsimp only [actualDicksonJacobianPullback, actualDicksonJacobianNorm]
  exact (actualDicksonNormInput L n k g h xi hd he hs ht).norm_pullback

#print axioms PaperIIExternal.ActualRank.actual_dickson_jacobian_norm_pullback

end Old
end
end PaperIIExternal.ActualRank
