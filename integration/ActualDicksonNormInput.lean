import ActualDicksonPointedJacobianInput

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

attribute [local irreducible] gluedQuotientCurve gluedCurveStructure
  actualOldDenominatorMorphism actualDicksonJacobian curveBranchBasePoint
attribute [local reducible] actualDicksonPointedJacobianInput

set_option diagnostics true in
set_option profiler true in
set_option maxHeartbeats 2500000 in
def actualDicksonNormInput : FiniteRankJacobianInput L where
  source := actualDicksonPointedJacobianInput L (n*(2*k+1)) g xi hd hs
  target := actualDicksonPointedJacobianInput L n h xi he ht
  morphism := actualOldDenominatorMorphism L n k g h xi hd he hs
  over_base := actual_old_denominator_over_base L n k g h xi hd he hs
  degree := 2*k+1
  degree_rank := actual_old_denominator_rank L n k g h xi hd he hs ht
  positive := Nat.zero_lt_succ (2*k)

theorem actual_dickson_norm_input_degree :
    (actualDicksonNormInput L n k g h xi hd he hs ht).degree = 2*k+1 := rfl

#print axioms PaperIIExternal.ActualRank.actualDicksonNormInput
#print axioms PaperIIExternal.ActualRank.actual_dickson_norm_input_degree

end Old
end
end PaperIIExternal.ActualRank
