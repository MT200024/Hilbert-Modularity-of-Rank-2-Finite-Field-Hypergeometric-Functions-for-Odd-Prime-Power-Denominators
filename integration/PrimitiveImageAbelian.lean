import PrimitiveImageFieldProduct
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVarietyEquivalentDefinitions
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
import Mathlib.FieldTheory.Perfect

/-! Image of an endomorphism of an abelian variety over a characteristic-zero
field. The image is the SAME closed scheme image as in the verified subgroup
construction, not an assumed abelian variety. Specialization to the
manuscript's cleared CRT projector is still a separate obligation. -/
namespace PaperIIExternal.PrimitiveSubgroup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
noncomputable section
universe u

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
theorem image_abelian_variety_over_charZero {K : Type u} [Field K] [CharZero K]
    (G : Grp (Over (Spec (CommRingCat.of K)))) [IsAbelianVariety K G.X]
    (f : G.X ⟶ G.X) [IsMonHom f] [QuasiCompact f.left] :
    ∃ B : ClosedSubgroupScheme G,
      ∃ e : imageObject G f ≅ B.carrier.X,
        imageInclusion G f = e.hom ≫ B.ι.hom.hom ∧
        IsAbelianVariety K B.carrier.X := by
  obtain ⟨B,e,he⟩ := image_closed_subgroup_over_field G f
  let r : G.X ⟶ B.carrier.X := imageProjection G f ≫ e.hom
  letI : IsClosedImmersion B.ι.hom.hom.left := B.isClosedImmersion
  letI : IsProper B.carrier.X.hom := by
    rw [← Over.w B.ι.hom.hom]
    infer_instance
  letI : IsIso e.hom.left := by
    change IsIso ((Over.forget _).map e.hom)
    infer_instance
  letI : IsSchemeTheoreticallyDominant (imageProjection G f).left :=
    toImage_isSchemeTheoreticallyDominant f.left
  letI : QuasiCompact (imageProjection G f).left := by
    change QuasiCompact f.left.toImage
    infer_instance
  letI : IsSchemeTheoreticallyDominant r.left := by
    change IsSchemeTheoreticallyDominant ((imageProjection G f).left ≫ e.hom.left)
    infer_instance
  letI : QuasiCompact r.left := by
    change QuasiCompact ((imageProjection G f).left ≫ e.hom.left)
    infer_instance
  letI : IsDominant r.left := inferInstance
  letI : IsIntegral G.X.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (f := G.X.hom)
  letI : IsReduced G.X.left := inferInstance
  letI : IsReduced B.carrier.X.left :=
    IsSchemeTheoreticallyDominant.isReduced r.left
  letI : GeometricallyReduced B.carrier.X.hom :=
    geometricallyReduced_of_isReduced B.carrier.X.hom
  letI : GeometricallyConnected G.X.hom := geometricallyConnected_of_isAbelianVariety K G.X
  letI : ConnectedSpace G.X.left := GeometricallyConnected.connectedSpace_of_subsingleton G.X.hom
  letI : ConnectedSpace B.carrier.X.left := by
    rw [connectedSpace_iff_univ, ← r.left.denseRange.closure_eq]
    exact (isConnected_range r.left.continuous).closure
  exact ⟨B,e,he,isAbelianVariety_of_isProper_of_connectedSpace_of_geometricallyReduced K B.carrier.X⟩

end
end PaperIIExternal.PrimitiveSubgroup
#print axioms PaperIIExternal.PrimitiveSubgroup.image_abelian_variety_over_charZero
