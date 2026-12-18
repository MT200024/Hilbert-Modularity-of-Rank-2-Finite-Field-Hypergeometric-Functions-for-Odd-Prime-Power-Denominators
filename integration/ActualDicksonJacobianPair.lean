import ActualDicksonNormInput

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

-- Keep the input record opaque during elaboration, so the result type
-- is expressed by projections of one small constant.
attribute [local irreducible] actualDicksonNormInput

set_option diagnostics true in
set_option profiler true in
set_option maxHeartbeats 2000000 in
def actualDicksonJacobianMapPair :=
  (actualDicksonNormInput L n k g h xi hd he hs ht).mapPair

#print axioms PaperIIExternal.ActualRank.actualDicksonJacobianMapPair

end Old
end
end PaperIIExternal.ActualRank
