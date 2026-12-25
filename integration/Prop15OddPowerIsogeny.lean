import ActualPrimitiveJacobianIsogeny
import DicksonOddGenusDimension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open Faltings PaperIIExternal.RelativeNorm PaperIIExternal.PrimitiveSubgroup
open scoped CategoryTheory.MonObj
namespace PaperIIExternal.PrimitiveJacobian
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group


open PaperIIExternal PaperIIExternal.ActualRank PaperIIClean.Manuscript.ToricGeometry
open Polynomial
attribute [local irreducible] actualDicksonNormInput

variable (L : Type u) [Field L] [CharZero L]
variable (k a : ℕ) (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1)

/- At the adjacent levels p^(a+1) and p^a, no degree, separability,
norm or projector hypotheses are supplied by the caller. This includes
a = 0. The formula works for any odd step p = 2*k+1. -/
set_option maxHeartbeats 12000000 in
theorem odd_power_complement_isogeny :
    let n := (2*k+1)^a
    let hn : Odd n := (show Odd (2*k+1) from ⟨k,rfl⟩).pow
    let hN : Odd (n*(2*k+1)) := hn.mul (show Odd (2*k+1) from ⟨k,rfl⟩)
    let g := (n*(2*k+1)-1)/2
    let h := (n-1)/2
    let hd := dickson_odd_branch_degree L (n*(2*k+1)) xi hN
    let he := dickson_odd_branch_degree L n xi hn
    let hs := dickson_branch_separable_nonsingular L (n*(2*k+1))
      (by dsimp [n]; positivity) xi h0 h1
    let ht := dickson_branch_separable_nonsingular L n
      (by dsimp [n]; positivity) xi h0 h1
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
        IsMonHom (primitiveComplementSum G H
          (actualDicksonJacobianPullback L n k g h xi hd he hs ht) B) ∧
        IsFinite (primitiveComplementSum G H
          (actualDicksonJacobianPullback L n k g h xi hd he hs ht) B).left ∧
        Surjective (primitiveComplementSum G H
          (actualDicksonJacobianPullback L n k g h xi hd he hs ht) B).left := by
  exact actual_dickson_primitive_complement_group_isogeny L ((2*k+1)^a) k
    ((((2*k+1)^a)*(2*k+1)-1)/2) (((2*k+1)^a-1)/2) xi
    (dickson_odd_branch_degree L _ xi
      ((show Odd (2*k+1) from ⟨k,rfl⟩).pow.mul (show Odd (2*k+1) from ⟨k,rfl⟩)))
    (dickson_odd_branch_degree L _ xi (show Odd (2*k+1) from ⟨k,rfl⟩).pow)
    (dickson_branch_separable_nonsingular L _ (by positivity) xi h0 h1)
    (dickson_branch_separable_nonsingular L _ (by positivity) xi h0 h1)

end
end PaperIIExternal.PrimitiveJacobian

#print axioms PaperIIExternal.PrimitiveJacobian.odd_power_complement_isogeny
