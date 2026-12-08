import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Variety.Defs.SchemeTheoreticImage

/-! Scheme-theoretic realization of the image of a cleared projector.
This is an actual closed subscheme, not a supplied abstract factor.
The specialization to the manuscript CRT endomorphism and the
group-scheme structure are separate obligations. -/
namespace PaperIIExternal.PrimitiveImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
variable {X S : Scheme.{u}} (s : X ⟶ S) (e : X ⟶ X)

def imageOver : Over S := Over.mk (e.imageι ≫ s)

def inclusion : imageOver s e ⟶ Over.mk s := Over.homMk e.imageι

set_option backward.isDefEq.respectTransparency false in
def projection (he : e ≫ s = s) : Over.mk s ⟶ imageOver s e :=
  Over.homMk e.toImage (by
    change e.toImage ≫ (e.imageι ≫ s) = s
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f : X ⟶ X => f ≫ s) e.toImage_imageι).trans he))

theorem projection_inclusion (he : e ≫ s = s) :
    (projection s e he ≫ inclusion s e).left = e :=
  e.toImage_imageι

set_option maxHeartbeats 4000000 in
theorem image_geometry [IsIntegral X] [IsProper s] (he : e ≫ s = s) :
    IsClosedImmersion e.imageι ∧ IsProper (e.imageι ≫ s) ∧
      IsIntegral e.image ∧ AlgebraicGeometry.Surjective e.toImage := by
  letI : IsProper (e ≫ s) := by rw [he]; infer_instance
  letI : IsProper e := IsProper.of_comp e s
  letI : IsSchemeTheoreticallyDominant e.toImage :=
    toImage_isSchemeTheoreticallyDominant e
  letI : IsReduced e.image := IsSchemeTheoreticallyDominant.isReduced e.toImage
  letI : AlgebraicGeometry.Surjective e.toImage := inferInstance
  letI : IrreducibleSpace e.image :=
    e.toImage.surjective.irreducibleSpace e.toImage.continuous
  exact ⟨inferInstance, inferInstance,
    (isIntegral_iff_irreducibleSpace_and_isReduced e.image).2
      ⟨inferInstance, inferInstance⟩, inferInstance⟩

set_option maxHeartbeats 4000000 in
/-- A commuting actual endomorphism restricts to the scheme image.
This is the geometric step needed to restrict the deck operator to
the image of a polynomial in that operator. -/
theorem exists_restriction (t : X ⟶ X) [QuasiCompact e]
    (h : e ≫ t = t ≫ e) :
    ∃ b : e.image ⟶ e.image, b ≫ e.imageι = e.imageι ≫ t := by
  letI := toImage_isSchemeTheoreticallyDominant e
  let m := e.imageι ≫ t
  have hd : (e.toImage ≫ m).ker = m.ker := by
    rw [Scheme.Hom.ker_comp, e.toImage.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  have hfac : e.toImage ≫ m = t ≫ e := by
    dsimp [m]
    rw [← Category.assoc, e.toImage_imageι, h]
  have hker : e.ker ≤ m.ker := by
    rw [← hd, hfac]
    exact Scheme.Hom.le_ker_comp _ _
  exact ⟨IsClosedImmersion.lift e.ker.subschemeι m
      (by simpa [e.ker.ker_subschemeι] using hker),
    IsClosedImmersion.lift_fac _ _ _⟩

theorem restriction_unique (t : X ⟶ X) (b c : e.image ⟶ e.image)
    (hb : b ≫ e.imageι = e.imageι ≫ t)
    (hc : c ≫ e.imageι = e.imageι ≫ t) : b = c :=
  (cancel_mono e.imageι).1 (hb.trans hc.symm)

end
end PaperIIExternal.PrimitiveImage
#print axioms PaperIIExternal.PrimitiveImage.imageOver
#print axioms PaperIIExternal.PrimitiveImage.projection
#print axioms PaperIIExternal.PrimitiveImage.projection_inclusion
#print axioms PaperIIExternal.PrimitiveImage.image_geometry
#print axioms PaperIIExternal.PrimitiveImage.exists_restriction
#print axioms PaperIIExternal.PrimitiveImage.restriction_unique
