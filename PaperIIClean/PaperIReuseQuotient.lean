import PaperIIClean.EulerQuotientGeometry
import PaperIIClean.CompletedCuspParity
import Mathlib.AlgebraicGeometry.FunctionField

/-! Paper I GaloisRealizationQuotientFunctionField: take the actual
generic stalk map of a selected quotient morphism, not a separately
chosen field embedding. The actual coordinate pullback and invariance
must be checked on that morphism. -/
namespace PaperIIClean.Manuscript.PaperIReuse
open AlgebraicGeometry CategoryTheory
noncomputable section

def genericStalkPullback {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (q : X ⟶ Y) (hq : q.base (genericPoint X) = genericPoint Y) :
    Y.functionField →+* X.functionField :=
  let specialize := Y.presheaf.stalkSpecializes (specializes_of_eq hq)
  (q.stalkMap (genericPoint X)).hom.comp specialize.hom

variable {F : Type*} [Field F]

def genericStalkAlgPullback {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [Algebra F X.functionField] [Algebra F Y.functionField]
    (q : X ⟶ Y) (hq : q.base (genericPoint X) = genericPoint Y)
    (hb : ∀ a : F, genericStalkPullback q hq (algebraMap F Y.functionField a) =
      algebraMap F X.functionField a) : Y.functionField →ₐ[F] X.functionField where
  toRingHom := genericStalkPullback q hq
  commutes' := hb

/-- Identify the image of the actual quotient morphism with the two-coordinate
field using the fixed-field theorem already proved in Paper II. -/
theorem quotient_stalk_image {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [Algebra F X.functionField] [Algebra F Y.functionField]
    (q : X ⟶ Y) (hq : q.base (genericPoint X) = genericPoint Y)
    (hb : ∀ a : F, genericStalkPullback q hq (algebraMap F Y.functionField a) =
      algebraMap F X.functionField a)
    (xi : F) (u x : X.functionField) (k : ℕ)
    (c : X.functionField ≃ₐ[F] X.functionField)
    (hxi : xi ≠ 0) (h2 : (2 : X.functionField) ≠ 0)
    (hu : u ≠ 0) (hu1 : u-1 ≠ 0)
    (hgen : IntermediateField.adjoin F ({u,x} : Set X.functionField) = ⊤)
    (hz : c (u+u⁻¹) = u+u⁻¹)
    (hw : c (DicksonQuotient.quotientW xi u x k) =
      DicksonQuotient.quotientW xi u x k)
    (hne : c u ≠ u)
    (z w : Y.functionField)
    (hZ : genericStalkPullback q hq z = u+u⁻¹)
    (hW : genericStalkPullback q hq w = DicksonQuotient.quotientW xi u x k)
    (hinv : ∀ y, c (genericStalkPullback q hq y) = genericStalkPullback q hq y) :
    (genericStalkAlgPullback q hq hb).fieldRange =
      DicksonQuotient.quotientField xi u x k := by
  let f := genericStalkAlgPullback q hq hb
  obtain ⟨_,hfix⟩ := DicksonQuotient.quotient_fixed_field_of_involution
    xi u x k c hxi h2 hu hu1 hgen hz hw hne
  apply le_antisymm
  · rw [← hfix]
    intro t ht
    obtain ⟨y,rfl⟩ := AlgHom.mem_fieldRange.mp ht
    apply (IntermediateField.mem_fixedField_iff (Subgroup.zpowers c) (f y)).mpr
    intro s hs
    have hh : Subgroup.zpowers c ≤ MulAction.stabilizer _ (f y) :=
      Subgroup.zpowers_le.mpr (hinv y)
    exact hh hs
  · apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rcases Set.mem_insert_iff.mp hy with he | he
    · exact AlgHom.mem_fieldRange.mpr ⟨z, hZ.trans he.symm⟩
    · have h' := Set.mem_singleton_iff.mp he
      exact AlgHom.mem_fieldRange.mpr ⟨w, hW.trans h'.symm⟩

end
end PaperIIClean.Manuscript.PaperIReuse
#print axioms PaperIIClean.Manuscript.PaperIReuse.genericStalkPullback
#print axioms PaperIIClean.Manuscript.PaperIReuse.quotient_stalk_image
