import Prop15NormKernel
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

set_option maxHeartbeats 8000000 in
theorem universal_kernel_unique (B C : ClosedSubgroupScheme G)
    [IsAbelianVariety L B.carrier.X] [IsAbelianVariety L C.carrier.X]
    (hb : universalNormKernel G H pNorm B) (hc : universalNormKernel G H pNorm C) :
    ∃ e : B.carrier.X ≅ C.carrier.X, IsMonHom e.hom ∧ IsMonHom e.inv ∧
      e.hom ≫ C.ι.hom.hom = B.ι.hom.hom ∧ e.inv ≫ B.ι.hom.hom = C.ι.hom.hom := by
  obtain ⟨f,⟨hf,ef⟩,_⟩ := hc.2 B.carrier B.ι.hom.hom hb.1
  obtain ⟨g,⟨hg,eg⟩,_⟩ := hb.2 C.carrier C.ι.hom.hom hc.1
  letI : IsClosedImmersion B.ι.hom.hom.left := B.isClosedImmersion
  letI : IsClosedImmersion C.ι.hom.hom.left := C.isClosedImmersion
  letI : Mono B.ι.hom.hom := Over.mono_of_mono_left _
  letI : Mono C.ι.hom.hom := Over.mono_of_mono_left _
  have fg : f ≫ g = 𝟙 _ := by
    apply (cancel_mono B.ι.hom.hom).1
    rw [Category.assoc, eg, ef, Category.id_comp]
  have gf : g ≫ f = 𝟙 _ := by
    apply (cancel_mono C.ι.hom.hom).1
    rw [Category.assoc, ef, eg, Category.id_comp]
  exact ⟨⟨f,g,fg,gf⟩,hf,hg,ef,eg⟩
end
end
end PaperIIExternal.PrimitiveJacobian
#print axioms PaperIIExternal.PrimitiveJacobian.universal_kernel_unique
