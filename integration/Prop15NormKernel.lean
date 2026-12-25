import ActualPrimitiveJacobianIsogeny
import DicksonOddGenusDimension
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Characterize the image by its universal property among abelian
varieties killed by norm. Multiplication by the degree gives a
schematically dominant cover, so the factorization is integral. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open Faltings PaperIIExternal.RelativeNorm PaperIIExternal.PrimitiveSubgroup
open scoped CategoryTheory.MonObj
namespace PaperIIExternal.PrimitiveJacobian
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group


section
variable {L : Type u} [Field L] [CharZero L]
variable (G H : Grp (Over (Spec (.of L)))) (pNorm : G.X ⟶ H.X)
variable (pBack : H.X ⟶ G.X) (d : ℤ)

def universalNormKernel (B : ClosedSubgroupScheme G) : Prop :=
  B.ι.hom.hom ≫ pNorm = 1 ∧
  ∀ (T : Grp (Over (Spec (.of L)))) [IsAbelianVariety L T.X]
    (a : T.X ⟶ G.X) [IsMonHom a], a ≫ pNorm = 1 →
    ∃! u : T.X ⟶ B.carrier.X, IsMonHom u ∧ u ≫ B.ι.hom.hom = a

set_option maxHeartbeats 8000000 in
theorem projector_universal_norm_kernel
    [IsAbelianVariety L G.X] [IsAbelianVariety L H.X] [IsCommMonObj G.X]
    [IsMonHom pNorm] [IsMonHom pBack]
    (hd : d ≠ 0) (h : pBack ≫ pNorm = (𝟙 H.X)^d)
    (B : ClosedSubgroupScheme G)
    (e : imageObject G (clearedProjector G H pNorm pBack d) ≅ B.carrier.X)
    (he : imageInclusion G (clearedProjector G H pNorm pBack d) =
      e.hom ≫ B.ι.hom.hom) :
    universalNormKernel G H pNorm B := by
  let f := clearedProjector G H pNorm pBack d
  let r := imageProjection G f ≫ e.hom
  let i := B.ι.hom.hom
  have hr : r ≫ i = f := by
    dsimp only [r, i, f]
    rw [Category.assoc, ← he, projection_comp_inclusion]
  letI : IsProper (f.left ≫ G.X.hom) := by
    rw [Over.w f]
    infer_instance
  letI : IsProper f.left := IsProper.of_comp f.left G.X.hom
  letI : IsSchemeTheoreticallyDominant (imageProjection G f).left :=
    toImage_isSchemeTheoreticallyDominant f.left
  letI : IsIso e.hom.left := by
    change IsIso ((Over.forget _).map e.hom)
    infer_instance
  letI : IsSchemeTheoreticallyDominant r.left := by
    change IsSchemeTheoreticallyDominant ((imageProjection G f).left ≫ e.hom.left)
    infer_instance
  letI : IsClosedImmersion i.left := B.isClosedImmersion
  letI : Mono i := Over.mono_of_mono_left i
  letI : IsMonHom i := by
    change IsMonHom B.ι.hom.hom
    infer_instance
  letI : IsMonHom f := clearedProjector_isMonHom G H pNorm pBack d
  have hv : i ≫ pNorm = 1 :=
    primitive_image_norm_zero G H pNorm pBack d B h r hr
  refine ⟨hv, ?_⟩
  intro T hT a ha hzero
  let m : T.X ⟶ T.X := (𝟙 T.X)^d
  letI : IsIntegral T.X.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (f := T.X.hom)
  letI : Surjective m.left := (multiplication_isogeny_charZero T.X d hd).2
  letI : IsSchemeTheoreticallyDominant m.left :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have eq : m ≫ a = a ≫ f := by
    change ((𝟙 T.X)^d) ≫ a = a ≫ clearedProjector G H pNorm pBack d
    rw [GrpObj.zpow_comp, Category.id_comp,
      clearedProjector_on_kernel G H pNorm pBack d a hzero]
  obtain ⟨t,ht⟩ := image_factor_of_dominant G f m a a eq
  let u := t ≫ e.hom
  have hu : u ≫ i = a := by
    change (t ≫ e.hom) ≫ B.ι.hom.hom = a
    rw [Category.assoc, ← he]
    exact ht
  have hm : IsMonHom u := by
    apply isMonHom_of_point_mul
    intro S x y
    apply (cancel_mono i).1
    simp only [Category.assoc, hu, MonObj.mul_comp]
  refine ⟨u, ⟨hm,hu⟩, ?_⟩
  intro v hv'
  exact (cancel_mono i).1 (hv'.2.trans hu.symm)

open PaperIIExternal.ActualRank

def hasUniversalPrimitiveFactor (a : FiniteRankJacobianInput L) : Prop :=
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
        universalNormKernel G H a.normMap B ∧
        IsMonHom (primitiveComplementSum G H a.pullbackMap B) ∧
        IsFinite (primitiveComplementSum G H a.pullbackMap B).left ∧
        Surjective (primitiveComplementSum G H a.pullbackMap B).left

set_option maxHeartbeats 10000000 in
theorem jacobian_universal_primitive_factor (a : FiniteRankJacobianInput L) :
    hasUniversalPrimitiveFactor a := by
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
  obtain ⟨B,e,he,hB,hf,hs⟩ := jacobian_input_primitive_complement_isogeny a
  let i := B.ι.hom.hom
  let l : B.carrier.X ⊗ H.X ⟶ G.X := fst B.carrier.X H.X ≫ i
  let r : B.carrier.X ⊗ H.X ⟶ G.X := snd B.carrier.X H.X ≫ a.pullbackMap
  letI : IsMonHom l := by dsimp only [l,i]; infer_instance
  letI : IsMonHom r := by dsimp only [r]; infer_instance
  have hm : IsMonHom (primitiveComplementSum G H a.pullbackMap B) := by
    change IsMonHom (l * r)
    apply isMonHom_of_point_mul
    intro T x y
    simp only [MonObj.comp_mul, MonObj.mul_comp]
    exact mul_mul_mul_comm _ _ _ _
  exact ⟨B,e,he,hB,projector_universal_norm_kernel G H a.normMap a.pullbackMap
    (a.degree : ℤ) hd a.norm_pullback B e he,hm,hf,hs⟩
end

open PaperIIExternal PaperIIExternal.ActualRank PaperIIClean.Manuscript.ToricGeometry
open Polynomial

set_option maxHeartbeats 8000000 in
theorem odd_step_universal_primitive_factor
    (L : Type u) [Field L] [CharZero L] (n k : ℕ) (hn : Odd n)
    (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1) :
    let hN : Odd (n*(2*k+1)) := hn.mul (show Odd (2*k+1) from ⟨k,rfl⟩)
    let hd := dickson_odd_branch_degree L (n*(2*k+1)) xi hN
    let he := dickson_odd_branch_degree L n xi hn
    let ht := dickson_branch_separable_nonsingular L n (by obtain ⟨b,hb⟩ := hn; omega) xi h0 h1
    let hs := dickson_branch_separable_nonsingular L (n*(2*k+1))
      (Nat.mul_pos (by obtain ⟨b,hb⟩ := hn; omega) (by omega)) xi h0 h1
    hasUniversalPrimitiveFactor
      (actualDicksonNormInput L n k ((n*(2*k+1)-1)/2) ((n-1)/2) xi hd he hs ht) := by
  exact jacobian_universal_primitive_factor _

end
end PaperIIExternal.PrimitiveJacobian
#print axioms PaperIIExternal.PrimitiveJacobian.universalNormKernel
#print axioms PaperIIExternal.PrimitiveJacobian.projector_universal_norm_kernel
#print axioms PaperIIExternal.PrimitiveJacobian.hasUniversalPrimitiveFactor
#print axioms PaperIIExternal.PrimitiveJacobian.jacobian_universal_primitive_factor
#print axioms PaperIIExternal.PrimitiveJacobian.odd_step_universal_primitive_factor
