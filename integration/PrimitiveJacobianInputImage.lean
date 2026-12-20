import JacobianNormInputMaps
import PrimitiveJacobianProjector

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open Faltings PaperIIExternal.RelativeNorm PaperIIExternal.PrimitiveSubgroup
open scoped CategoryTheory.MonObj
namespace PaperIIExternal.PrimitiveJacobian
noncomputable section
universe u

-- The proof is generic in one small input record. No actual glued
-- Dickson scheme is unfolded in this proof.
set_option diagnostics true in
set_option maxHeartbeats 3000000 in
theorem jacobian_input_cleared_primitive_abelian_image
    {L : Type u} [Field L] [CharZero L] (a : FiniteRankJacobianInput L) :
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.source.jacobian.grpObj
    letI := a.target.jacobian.grpObj
    let G : Grp (Over (Spec (.of L))) := Grp.mk a.source.jacobian.J
    let H : Grp (Over (Spec (.of L))) := Grp.mk a.target.jacobian.J
    let f := clearedProjector G H a.normMap a.pullbackMap (a.degree : ℤ)
    ∃ B : ClosedSubgroupScheme G,
      ∃ e : imageObject G f ≅ B.carrier.X,
        imageInclusion G f = e.hom ≫ B.ι.hom.hom ∧
        IsAbelianVariety L B.carrier.X := by
  dsimp only [FiniteRankJacobianInput.normMap, FiniteRankJacobianInput.pullbackMap,
    FiniteRankJacobianInput.mapPair, jacobianNormPullbackPair]
  exact @jacobian_cleared_primitive_abelian_image L
    (inferInstance : Field L) (inferInstance : CharZero L)
    a.source.curve a.target.curve
    a.source.structuralMap a.target.structuralMap
    a.source.smoothCurve a.target.smoothCurve
    a.morphism a.over_base a.degree a.degree_rank a.positive
    a.source.jacobian a.target.jacobian
    a.source.point a.source.point_eq a.target.point a.target.point_eq

end
end PaperIIExternal.PrimitiveJacobian

#print axioms PaperIIExternal.PrimitiveJacobian.jacobian_input_cleared_primitive_abelian_image
