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

/-- Specialize the checked package once, with the same curve, rank,
and Jacobian instances. The return type is inferred from the term,
not re-elaborated as a separate dependent scheme expression. -/
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
def actualDicksonJacobianMapPair :=
  letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
  letI := dickson_smooth_projective_curve L n h xi he ht
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  jacobianNormPullbackPair sX sY JX JY σX hσX q hq
    (2*k+1) (by omega) σY hσY

#print axioms PaperIIExternal.ActualRank.actualDicksonJacobianMapPair

-- Both maps now project from the same specialization. Their underlying
-- definitions are still precisely the represented norm and pullback.
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
def actualDicksonJacobianNorm :=
  (actualDicksonJacobianMapPair L n k g h xi hd he hs ht).val.2

#print axioms PaperIIExternal.ActualRank.actualDicksonJacobianNorm

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
def actualDicksonJacobianPullback :=
  (actualDicksonJacobianMapPair L n k g h xi hd he hs ht).val.1

#print axioms PaperIIExternal.ActualRank.actualDicksonJacobianPullback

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

