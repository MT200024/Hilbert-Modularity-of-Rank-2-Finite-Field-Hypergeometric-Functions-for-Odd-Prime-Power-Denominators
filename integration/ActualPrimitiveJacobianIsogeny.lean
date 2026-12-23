import ActualPrimitiveJacobianImage
import PrimitiveJacobianInputIsogeny

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open Faltings PaperIIExternal.RelativeNorm PaperIIExternal.PrimitiveSubgroup
open scoped CategoryTheory.MonObj
namespace PaperIIExternal.PrimitiveJacobian
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group

section Dickson
open PaperIIExternal PaperIIExternal.ActualRank PaperIIClean.Manuscript.ToricGeometry
open Polynomial
attribute [local irreducible] actualDicksonNormInput

variable (L : Type u) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
variable (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
variable (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)

set_option diagnostics true in
set_option maxHeartbeats 3000000 in
theorem actual_dickson_primitive_complement_surjective :
    let a := actualDicksonNormInput L n k g h xi hd he hs ht
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.source.jacobian.grpObj
    letI := a.target.jacobian.grpObj
    let G : Grp (Over (Spec (.of L))) := Grp.mk a.source.jacobian.J
    let H : Grp (Over (Spec (.of L))) := Grp.mk a.target.jacobian.J
    let f := clearedProjector G H
      (actualDicksonJacobianNorm L n k g h xi hd he hs ht)
      (actualDicksonJacobianPullback L n k g h xi hd he hs ht)
      (a.degree : ℤ)
    ∃ B : ClosedSubgroupScheme G,
      ∃ e : imageObject G f ≅ B.carrier.X,
        imageInclusion G f = e.hom ≫ B.ι.hom.hom ∧
        IsAbelianVariety L B.carrier.X ∧
        Surjective (primitiveComplementSum G H
          (actualDicksonJacobianPullback L n k g h xi hd he hs ht) B).left ∧
        (IsFinite ((𝟙 G.X : G.X ⟶ G.X) ^ (a.degree : ℤ)).left ∧
          Surjective ((𝟙 G.X : G.X ⟶ G.X) ^ (a.degree : ℤ)).left) := by
  dsimp only [actualDicksonJacobianNorm, actualDicksonJacobianPullback]
  exact jacobian_input_primitive_complement_surjective
    (actualDicksonNormInput L n k g h xi hd he hs ht)


set_option diagnostics true in
set_option maxHeartbeats 3000000 in
theorem actual_dickson_primitive_complement_isogeny :
    let a := actualDicksonNormInput L n k g h xi hd he hs ht
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.source.jacobian.grpObj
    letI := a.target.jacobian.grpObj
    let G : Grp (Over (Spec (.of L))) := Grp.mk a.source.jacobian.J
    let H : Grp (Over (Spec (.of L))) := Grp.mk a.target.jacobian.J
    let f := clearedProjector G H
      (actualDicksonJacobianNorm L n k g h xi hd he hs ht)
      (actualDicksonJacobianPullback L n k g h xi hd he hs ht)
      (a.degree : ℤ)
    ∃ B : ClosedSubgroupScheme G,
      ∃ e : imageObject G f ≅ B.carrier.X,
        imageInclusion G f = e.hom ≫ B.ι.hom.hom ∧
        IsAbelianVariety L B.carrier.X ∧
        IsFinite (primitiveComplementSum G H
          (actualDicksonJacobianPullback L n k g h xi hd he hs ht) B).left ∧
        Surjective (primitiveComplementSum G H
          (actualDicksonJacobianPullback L n k g h xi hd he hs ht) B).left := by
  dsimp only [actualDicksonJacobianNorm, actualDicksonJacobianPullback]
  exact jacobian_input_primitive_complement_isogeny
    (actualDicksonNormInput L n k g h xi hd he hs ht)

end Dickson
end
end PaperIIExternal.PrimitiveJacobian

#print axioms PaperIIExternal.PrimitiveJacobian.actual_dickson_primitive_complement_surjective
#print axioms PaperIIExternal.PrimitiveJacobian.actual_dickson_primitive_complement_isogeny
