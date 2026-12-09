import PrimitiveImageSubgroup
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! Discharge the product dominance hypothesis over a field using
flat base change. The pullback square argument is adapted from the
pinned StacksFrontier.AlgebraicGeometry.Variety.Defs.SchemeTheoreticImage
proof of Stacks 04Q1. No primitive CRT endomorphism is assumed to exist. -/
namespace PaperIIExternal.PrimitiveSubgroup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
noncomputable section
universe u

set_option maxHeartbeats 8000000 in
theorem field_product_dominant {K : Type u} [Field K]
    {A B : Over (Spec (CommRingCat.of K))} (r : A ⟶ B)
    [IsSchemeTheoreticallyDominant r.left] [QuasiCompact r.left] :
    IsSchemeTheoreticallyDominant (r ⊗ₘ r).left := by
  have hR : IsPullback (r ▷ A).left (pullback.fst A.hom A.hom)
      (pullback.fst B.hom A.hom) r.left := by
    apply IsPullback.of_right
    · rw [Over.whiskerRight_left_snd, Over.w r]
      exact (IsPullback.of_hasPullback A.hom A.hom).flip
    · exact Over.whiskerRight_left_fst r
    · exact (IsPullback.of_hasPullback B.hom A.hom).flip
  have hL : IsPullback (B ◁ r).left (pullback.snd B.hom A.hom)
      (pullback.snd B.hom B.hom) r.left := by
    apply IsPullback.of_right
    · rw [Over.whiskerLeft_left_fst, Over.w r]
      exact IsPullback.of_hasPullback B.hom A.hom
    · exact Over.whiskerLeft_left_snd r
    · exact IsPullback.of_hasPullback B.hom B.hom
  letI : IsSchemeTheoreticallyDominant (r ▷ A).left :=
    IsSchemeTheoreticallyDominant.of_isPullback hR.flip
  letI : IsSchemeTheoreticallyDominant (B ◁ r).left :=
    IsSchemeTheoreticallyDominant.of_isPullback hL.flip
  rw [tensorHom_def]
  change IsSchemeTheoreticallyDominant ((r ▷ A).left ≫ (B ◁ r).left)
  infer_instance

set_option maxHeartbeats 8000000 in
theorem image_product_dominant_over_field {K : Type u} [Field K]
    (G : Grp (Over (Spec (CommRingCat.of K)))) (f : G.X ⟶ G.X)
    [QuasiCompact f.left] :
    IsSchemeTheoreticallyDominant
      (imageProjection G f ⊗ₘ imageProjection G f).left := by
  letI : IsSchemeTheoreticallyDominant (imageProjection G f).left :=
    toImage_isSchemeTheoreticallyDominant f.left
  letI : QuasiCompact (imageProjection G f).left := by
    change QuasiCompact f.left.toImage
    infer_instance
  exact field_product_dominant (imageProjection G f)

set_option maxHeartbeats 8000000 in
theorem image_closed_subgroup_over_field {K : Type u} [Field K]
    (G : Grp (Over (Spec (CommRingCat.of K)))) (f : G.X ⟶ G.X)
    [IsMonHom f] [QuasiCompact f.left] :
    ∃ B : ClosedSubgroupScheme G,
      ∃ e : imageObject G f ≅ B.carrier.X,
        imageInclusion G f = e.hom ≫ B.ι.hom.hom := by
  letI := image_product_dominant_over_field G f
  exact image_closed_subgroup G f

end
end PaperIIExternal.PrimitiveSubgroup
#print axioms PaperIIExternal.PrimitiveSubgroup.field_product_dominant
#print axioms PaperIIExternal.PrimitiveSubgroup.image_product_dominant_over_field
#print axioms PaperIIExternal.PrimitiveSubgroup.image_closed_subgroup_over_field
