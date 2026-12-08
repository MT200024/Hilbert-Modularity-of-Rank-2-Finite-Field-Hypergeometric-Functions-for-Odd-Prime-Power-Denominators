import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import StacksFrontier.AlgebraicGeometry.GroupScheme.Subgroups.Defs
import StacksFrontier.AlgebraicGeometry.Variety.Defs.SchemeTheoreticImage
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Group-scheme image of an actual homomorphism. The only additional
geometric input for multiplication is schematic dominance of the square
of the image projection. The base-field product dominance theorem and
specialization to the cleared primitive projector remain separate. -/
namespace PaperIIExternal.PrimitiveSubgroup
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
noncomputable section
universe u
variable {S : Scheme.{u}} (G : Grp (Over S)) (f : G.X ⟶ G.X)

def imageObject : Over S := Over.mk (f.left.imageι ≫ G.X.hom)

def imageInclusion : imageObject G f ⟶ G.X :=
  Over.homMk f.left.imageι

def imageProjection : G.X ⟶ imageObject G f :=
  Over.homMk f.left.toImage (by
    change f.left.toImage ≫ (f.left.imageι ≫ G.X.hom) = G.X.hom
    rw [← Category.assoc, f.left.toImage_imageι, Over.w f])

theorem projection_comp_inclusion :
    imageProjection G f ≫ imageInclusion G f = f := by
  ext
  exact f.left.toImage_imageι

/-- Descent of a factorization through the scheme image along a
schematically dominant map. This is the kernel-ideal argument used
for multiplication and inverse, not an abstract group assumption. -/
set_option maxHeartbeats 6000000 in
theorem image_factor_of_dominant {D H : Over S}
    (r : D ⟶ H) (a : H ⟶ G.X) (b : D ⟶ G.X)
    [IsSchemeTheoreticallyDominant r.left] (h : r ≫ a = b ≫ f) :
    ∃ m : H ⟶ imageObject G f, m ≫ imageInclusion G f = a := by
  have hleft : r.left ≫ a.left = b.left ≫ f.left :=
    congrArg (fun t : D ⟶ G.X => t.left) h
  have hd : (r.left ≫ a.left).ker = a.left.ker := by
    rw [Scheme.Hom.ker_comp, r.left.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  have hk : f.left.ker ≤ a.left.ker := by
    rw [← hd, hleft]
    exact Scheme.Hom.le_ker_comp _ _
  let l := IsClosedImmersion.lift f.left.ker.subschemeι a.left
    (by simpa [f.left.ker.ker_subschemeι] using hk)
  have hl : l ≫ f.left.imageι = a.left :=
    IsClosedImmersion.lift_fac _ _ _
  let m : H ⟶ imageObject G f := Over.homMk l (by
    change l ≫ (f.left.imageι ≫ G.X.hom) = H.hom
    rw [← Category.assoc, hl, Over.w a])
  refine ⟨m, ?_⟩
  ext
  exact hl

theorem image_unit_factor [IsMonHom f] :
    ∃ e : 𝟙_ (Over S) ⟶ imageObject G f,
      e ≫ imageInclusion G f = η[G.X] := by
  refine ⟨η[G.X] ≫ imageProjection G f, ?_⟩
  rw [Category.assoc, projection_comp_inclusion]
  exact IsMonHom.one_hom f

set_option maxHeartbeats 6000000 in
theorem image_inverse_factor [IsMonHom f] [QuasiCompact f.left] :
    ∃ i : imageObject G f ⟶ imageObject G f,
      i ≫ imageInclusion G f = imageInclusion G f ≫ ι[G.X] := by
  letI : IsSchemeTheoreticallyDominant (imageProjection G f).left :=
    toImage_isSchemeTheoreticallyDominant f.left
  apply image_factor_of_dominant G f (imageProjection G f)
    (imageInclusion G f ≫ ι[G.X]) ι[G.X]
  rw [← Category.assoc, projection_comp_inclusion]
  rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, GrpObj.inv_comp,
    Category.comp_id, Category.id_comp]

set_option maxHeartbeats 6000000 in
theorem image_multiplication_factor [IsMonHom f]
    [IsSchemeTheoreticallyDominant
      (imageProjection G f ⊗ₘ imageProjection G f).left] :
    ∃ m : imageObject G f ⊗ imageObject G f ⟶ imageObject G f,
      m ≫ imageInclusion G f =
        (imageInclusion G f ⊗ₘ imageInclusion G f) ≫ μ[G.X] := by
  apply image_factor_of_dominant G f
    (imageProjection G f ⊗ₘ imageProjection G f)
    ((imageInclusion G f ⊗ₘ imageInclusion G f) ≫ μ[G.X]) μ[G.X]
  rw [← Category.assoc, ← tensorHom_comp_tensorHom,
    projection_comp_inclusion]
  exact (IsMonHom.mul_hom f).symm

/-- Actual subgroup structure on the same closed scheme image, using
Stacks 0G8L. No chosen primitive abelian variety is a parameter. -/
set_option maxHeartbeats 8000000 in
theorem image_closed_subgroup [IsMonHom f] [QuasiCompact f.left]
    [IsSchemeTheoreticallyDominant
      (imageProjection G f ⊗ₘ imageProjection G f).left] :
    ∃ B : ClosedSubgroupScheme G,
      ∃ e : imageObject G f ≅ B.carrier.X,
        imageInclusion G f = e.hom ≫ B.ι.hom.hom := by
  letI : IsClosedImmersion (imageInclusion G f).left := by
    change IsClosedImmersion f.left.imageι
    infer_instance
  exact (isClosedSubgroupScheme_iff_factor G (imageInclusion G f)).2
    ⟨image_unit_factor G f, image_multiplication_factor G f,
      image_inverse_factor G f⟩

end
end PaperIIExternal.PrimitiveSubgroup
#print axioms PaperIIExternal.PrimitiveSubgroup.imageObject
#print axioms PaperIIExternal.PrimitiveSubgroup.imageProjection
#print axioms PaperIIExternal.PrimitiveSubgroup.projection_comp_inclusion
#print axioms PaperIIExternal.PrimitiveSubgroup.image_factor_of_dominant
#print axioms PaperIIExternal.PrimitiveSubgroup.image_unit_factor
#print axioms PaperIIExternal.PrimitiveSubgroup.image_inverse_factor
#print axioms PaperIIExternal.PrimitiveSubgroup.image_multiplication_factor
#print axioms PaperIIExternal.PrimitiveSubgroup.image_closed_subgroup
