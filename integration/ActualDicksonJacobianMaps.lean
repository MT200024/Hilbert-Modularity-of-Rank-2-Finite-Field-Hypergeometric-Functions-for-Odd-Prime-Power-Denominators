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
-- Use the shared input projections to isolate wrapper normalization.
-- Named-wrapper correspondence remains a separate certification obligation.
theorem actual_dickson_jacobian_norm_pullback :
    let a := actualDicksonNormInput L n k g h xi hd he hs ht
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.target.jacobian.grpObj
    a.pullbackMap ≫ a.normMap =
        (𝟙 a.target.jacobian.J) ^ (a.degree : ℤ) :=
  (actualDicksonNormInput L n k g h xi hd he hs ht).norm_pullback

#print axioms PaperIIExternal.ActualRank.actual_dickson_jacobian_norm_pullback

-- Keep the successful shared-input formulation; rewrite only the scalar
-- degree using the independently audited rank identification.
set_option maxHeartbeats 2000000 in
theorem actual_dickson_jacobian_norm_pullback_explicit_degree :
    let a := actualDicksonNormInput L n k g h xi hd he hs ht
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.target.jacobian.grpObj
    a.pullbackMap ≫ a.normMap =
        (𝟙 a.target.jacobian.J) ^ ((2*k+1 : ℕ) : ℤ) := by
  dsimp only
  rw [← actual_dickson_norm_input_degree L n k g h xi hd he hs ht]
  exact actual_dickson_jacobian_norm_pullback L n k g h xi hd he hs ht

#print axioms PaperIIExternal.ActualRank.actual_dickson_jacobian_norm_pullback_explicit_degree

-- Check each definitional correspondence separately, avoiding simplifier
-- congruence over the specialized dependent Jacobian construction.
set_option maxHeartbeats 2000000 in
theorem actual_dickson_named_pullback_eq :
    let a := actualDicksonNormInput L n k g h xi hd he hs ht
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    actualDicksonJacobianPullback L n k g h xi hd he hs ht = a.pullbackMap :=
  rfl

#print axioms PaperIIExternal.ActualRank.actual_dickson_named_pullback_eq

set_option maxHeartbeats 2000000 in
theorem actual_dickson_named_norm_eq :
    let a := actualDicksonNormInput L n k g h xi hd he hs ht
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    actualDicksonJacobianNorm L n k g h xi hd he hs ht = a.normMap :=
  rfl

#print axioms PaperIIExternal.ActualRank.actual_dickson_named_norm_eq

-- Perform congruence with the geometric input abstract, not unfolded.
private theorem transport_named_maps (a : FiniteRankJacobianInput L) (d : ℤ) :
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.target.jacobian.grpObj
    ∀ (P : a.target.jacobian.J ⟶ a.source.jacobian.J)
      (Q : a.source.jacobian.J ⟶ a.target.jacobian.J),
      P = a.pullbackMap → Q = a.normMap →
      a.pullbackMap ≫ a.normMap = (𝟙 a.target.jacobian.J) ^ d →
      P ≫ Q = (𝟙 a.target.jacobian.J) ^ d := by
  intro P Q hp hq hc
  rw [hp, hq]
  exact hc

-- Named wrappers of the same geometric input; no additional geometry assumed.
set_option maxHeartbeats 2000000 in
theorem actual_dickson_named_norm_pullback :
    let a := actualDicksonNormInput L n k g h xi hd he hs ht
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.target.jacobian.grpObj
    actualDicksonJacobianPullback L n k g h xi hd he hs ht ≫
      actualDicksonJacobianNorm L n k g h xi hd he hs ht =
        (𝟙 a.target.jacobian.J) ^ ((2*k+1 : ℕ) : ℤ) :=
  transport_named_maps L (actualDicksonNormInput L n k g h xi hd he hs ht)
    ((2*k+1 : ℕ) : ℤ)
    (actualDicksonJacobianPullback L n k g h xi hd he hs ht)
    (actualDicksonJacobianNorm L n k g h xi hd he hs ht)
    (actual_dickson_named_pullback_eq L n k g h xi hd he hs ht)
    (actual_dickson_named_norm_eq L n k g h xi hd he hs ht)
    (actual_dickson_jacobian_norm_pullback_explicit_degree L n k g h xi hd he hs ht)

#print axioms PaperIIExternal.ActualRank.actual_dickson_named_norm_pullback

private theorem square_from_composite {C : Type*} [Category C] {X Y : C}
    (P : Y ⟶ X) (Q : X ⟶ Y) (D : Y ⟶ Y) (h : P ≫ Q = D) :
    (Q ≫ P) ≫ (Q ≫ P) = Q ≫ D ≫ P := by
  rw [← h]
  simp only [Category.assoc]

/- The pullback after norm on the larger Jacobian factors on its
second iterate through multiplication by the actual old-map degree. -/
set_option maxHeartbeats 4000000 in
theorem actual_dickson_transfer_square :
    let a := actualDicksonNormInput L n k g h xi hd he hs ht
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.target.jacobian.grpObj
    let P := actualDicksonJacobianPullback L n k g h xi hd he hs ht
    let Q := actualDicksonJacobianNorm L n k g h xi hd he hs ht
    (Q ≫ P) ≫ (Q ≫ P) = Q ≫ ((𝟙 a.target.jacobian.J) ^ ((2*k+1 : ℕ) : ℤ)) ≫ P :=
  square_from_composite
    (actualDicksonJacobianPullback L n k g h xi hd he hs ht)
    (actualDicksonJacobianNorm L n k g h xi hd he hs ht) _
    (actual_dickson_named_norm_pullback L n k g h xi hd he hs ht)

#print axioms PaperIIExternal.ActualRank.actual_dickson_transfer_square

end Old
end
end PaperIIExternal.ActualRank
