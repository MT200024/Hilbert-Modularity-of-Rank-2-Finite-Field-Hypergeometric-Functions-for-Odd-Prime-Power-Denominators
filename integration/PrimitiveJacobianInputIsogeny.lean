import PrimitiveJacobianInputImage
import PrimitiveJacobianIsogeny

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open Faltings PaperIIExternal.RelativeNorm PaperIIExternal.PrimitiveSubgroup
open scoped CategoryTheory.MonObj
namespace PaperIIExternal.PrimitiveJacobian
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group

/- For the very same constructed primitive image, the complement sum is
surjective and multiplication by the degree on the source Jacobian is
finite and surjective. The finite kernel of the sum itself is not asserted. -/
set_option diagnostics true in
set_option maxHeartbeats 3000000 in
theorem jacobian_input_primitive_complement_surjective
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
        IsAbelianVariety L B.carrier.X ∧
        Surjective (primitiveComplementSum G H a.pullbackMap B).left ∧
        (IsFinite ((𝟙 G.X : G.X ⟶ G.X) ^ (a.degree : ℤ)).left ∧
          Surjective ((𝟙 G.X : G.X ⟶ G.X) ^ (a.degree : ℤ)).left) := by
  letI := a.source.smoothCurve
  letI := a.target.smoothCurve
  letI := a.source.jacobian.grpObj
  letI := a.target.jacobian.grpObj
  let G : Grp (Over (Spec (.of L))) := Grp.mk a.source.jacobian.J
  let H : Grp (Over (Spec (.of L))) := Grp.mk a.target.jacobian.J
  letI : IsAbelianVariety L G.X := a.source.jacobian.isAbelianVariety
  have hd : (a.degree : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt a.positive)
  obtain ⟨B, e, he, hB⟩ := jacobian_input_cleared_primitive_abelian_image a
  exact ⟨B, e, he, hB,
    primitive_complement_sum_surjective G H a.normMap a.pullbackMap
      (a.degree : ℤ) B hd e he,
    multiplication_isogeny_charZero G.X (a.degree : ℤ) hd⟩


set_option diagnostics true in
set_option maxHeartbeats 5000000 in
theorem jacobian_input_primitive_complement_isogeny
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
        IsAbelianVariety L B.carrier.X ∧
        IsFinite (primitiveComplementSum G H a.pullbackMap B).left ∧
        Surjective (primitiveComplementSum G H a.pullbackMap B).left := by
  letI := a.source.smoothCurve
  letI := a.target.smoothCurve
  letI := a.source.jacobian.grpObj
  letI := a.target.jacobian.grpObj
  letI := a.degree_rank
  let G : Grp (Over (Spec (.of L))) := Grp.mk a.source.jacobian.J
  let H : Grp (Over (Spec (.of L))) := Grp.mk a.target.jacobian.J
  letI : IsAbelianVariety L G.X := a.source.jacobian.isAbelianVariety
  letI : IsAbelianVariety L H.X := a.target.jacobian.isAbelianVariety
  letI : IsCommMonObj G.X := isCommMonObj_of_isProper_of_geometricallyIntegral G.X
  letI : IsMonHom a.normMap := by
    apply isMonHom_of_point_mul
    exact representedPicZeroMap_mul a.source.structuralMap a.target.structuralMap
      a.source.jacobian a.target.jacobian a.source.point a.source.point_eq
      (picZeroNorm a.source.structuralMap a.target.structuralMap
        a.morphism a.over_base a.degree a.positive)
  letI : IsMonHom a.pullbackMap := by
    apply isMonHom_of_point_mul
    exact representedPicZeroMap_mul a.target.structuralMap a.source.structuralMap
      a.target.jacobian a.source.jacobian a.target.point a.target.point_eq
      (picZeroPullback a.source.structuralMap a.target.structuralMap
        a.morphism a.over_base)
  have hd : (a.degree : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt a.positive)
  obtain ⟨B, e, he, hB⟩ := jacobian_input_cleared_primitive_abelian_image a
  letI : IsAbelianVariety L B.carrier.X := hB
  exact ⟨B, e, he, hB,
    primitive_complement_sum_finite G H a.normMap a.pullbackMap
      (a.degree : ℤ) B hd a.norm_pullback e he,
    primitive_complement_sum_surjective G H a.normMap a.pullbackMap
      (a.degree : ℤ) B hd e he⟩

end
end PaperIIExternal.PrimitiveJacobian

#print axioms PaperIIExternal.PrimitiveJacobian.jacobian_input_primitive_complement_surjective
#print axioms PaperIIExternal.PrimitiveJacobian.jacobian_input_primitive_complement_isogeny
