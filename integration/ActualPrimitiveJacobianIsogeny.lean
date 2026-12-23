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

/- Keep group-object instance synthesis on abstract objects, before
   substituting the large concrete Dickson Jacobian construction. -/
set_option maxHeartbeats 3000000 in
private theorem complementSum_isMonHom_abstract
    {L : Type u} [Field L] (G H : Grp (Over (Spec (.of L))))
    (pBack : H.X ⟶ G.X) (B : ClosedSubgroupScheme G)
    [IsCommMonObj G.X] [IsMonHom pBack] :
    IsMonHom (primitiveComplementSum G H pBack B) := by
  let l : B.carrier.X ⊗ H.X ⟶ G.X :=
    fst B.carrier.X H.X ≫ B.ι.hom.hom
  let r : B.carrier.X ⊗ H.X ⟶ G.X :=
    snd B.carrier.X H.X ≫ pBack
  letI : IsMonHom l := by
    dsimp only [l]
    infer_instance
  letI : IsMonHom r := by
    dsimp only [r]
    infer_instance
  change IsMonHom (l * r)
  apply isMonHom_of_point_mul
  intro T x y
  simp only [MonObj.comp_mul, MonObj.mul_comp]
  exact mul_mul_mul_comm _ _ _ _

set_option maxHeartbeats 3000000 in
private theorem input_primitive_group_isogeny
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
        IsMonHom (primitiveComplementSum G H a.pullbackMap B) ∧
        IsFinite (primitiveComplementSum G H a.pullbackMap B).left ∧
        Surjective (primitiveComplementSum G H a.pullbackMap B).left := by
  letI := a.source.smoothCurve
  letI := a.target.smoothCurve
  letI := a.source.jacobian.grpObj
  letI := a.target.jacobian.grpObj
  let G : Grp (Over (Spec (.of L))) := Grp.mk a.source.jacobian.J
  let H : Grp (Over (Spec (.of L))) := Grp.mk a.target.jacobian.J
  letI : IsAbelianVariety L G.X := a.source.jacobian.isAbelianVariety
  letI : IsCommMonObj G.X := isCommMonObj_of_isProper_of_geometricallyIntegral G.X
  letI : IsMonHom a.pullbackMap := by
    apply isMonHom_of_point_mul
    exact representedPicZeroMap_mul a.target.structuralMap a.source.structuralMap
      a.target.jacobian a.source.jacobian a.target.point a.target.point_eq
      (picZeroPullback a.source.structuralMap a.target.structuralMap
        a.morphism a.over_base)
  obtain ⟨B, e, he, hB, hf, hs⟩ := jacobian_input_primitive_complement_isogeny a
  exact ⟨B, e, he, hB, complementSum_isMonHom_abstract G H a.pullbackMap B, hf, hs⟩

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


/- The complementary sum itself preserves the group law; this packages the
   same finite surjective morphism with the missing group-object witness. -/
set_option diagnostics true in
set_option maxHeartbeats 3000000 in
theorem actual_dickson_primitive_complement_group_isogeny :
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
  dsimp only [actualDicksonJacobianNorm, actualDicksonJacobianPullback]
  exact input_primitive_group_isogeny
    (actualDicksonNormInput L n k g h xi hd he hs ht)


end Dickson
end
end PaperIIExternal.PrimitiveJacobian

#print axioms PaperIIExternal.PrimitiveJacobian.actual_dickson_primitive_complement_surjective
#print axioms PaperIIExternal.PrimitiveJacobian.actual_dickson_primitive_complement_isogeny
#print axioms PaperIIExternal.PrimitiveJacobian.actual_dickson_primitive_complement_group_isogeny
