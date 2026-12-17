import PrimitiveJacobianProjector
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowEtaleOfIsUnit
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.FiniteFibres

/-! Complementary-image isogeny bridge. Prove the actual characteristic-zero
multiplication isogeny and the factorization of multiplication through the
primitive scheme image and old pullback. The finite kernel of the complementary
sum and its identification with the manuscript's primitive character factor
remain separate; do not use this as a manuscript certificate. -/
namespace PaperIIExternal.PrimitiveJacobian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open PaperIIExternal.PrimitiveSubgroup
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group
variable {L : Type u} [Field L] [CharZero L]

theorem multiplication_isogeny_charZero
    (A : Over (Spec (.of L))) [GrpObj A] [IsAbelianVariety L A]
    (d : ℤ) (hd : d ≠ 0) :
    IsFinite ((𝟙 A : A ⟶ A)^d).left ∧
      Surjective ((𝟙 A : A ⟶ A)^d).left := by
  let f : A ⟶ A := (𝟙 A)^d
  have hdL : (d : L) ≠ 0 := by exact_mod_cast hd
  have hu : IsUnit (d : L) := isUnit_iff_ne_zero.mpr hdL
  letI : Etale f.left := Stacks.Groupoids.etale_zpow_id_left_of_isUnit A d hu
  letI : IsProper (f.left ≫ A.hom) := by
    rw [Over.w f]
    infer_instance
  letI : IsProper f.left := IsProper.of_comp f.left A.hom
  refine ⟨?_, Stacks.Groupoids.surjective_zpow_id_left_of_isUnit A d hu⟩
  exact (IsFinite.iff_isProper_and_locallyQuasiFinite f.left).mpr
    ⟨inferInstance,inferInstance⟩

variable (G H : Grp (Over (Spec (.of L)))) (pNorm : G.X ⟶ H.X)
variable (pBack : H.X ⟶ G.X) (d : ℤ)

theorem clearedProjector_kills_old [IsMonHom pBack]
    (h : pBack ≫ pNorm = (𝟙 H.X)^d) :
    pBack ≫ clearedProjector G H pNorm pBack d = 1 := by
  rw [clearedProjector, GrpObj.comp_div, GrpObj.comp_zpow, Category.comp_id,
    ← Category.assoc, h, GrpObj.zpow_comp, Category.id_comp]
  <;> rw [_root_.div_eq_mul_inv, _root_.mul_inv_cancel]

variable (B : ClosedSubgroupScheme G)

def primitiveComplementSum : B.carrier.X ⊗ H.X ⟶ G.X :=
  (fst B.carrier.X H.X ≫ B.ι.hom.hom) *
    (snd B.carrier.X H.X ≫ pBack)

def primitiveComplementSplit (r : G.X ⟶ B.carrier.X) :
    G.X ⟶ B.carrier.X ⊗ H.X :=
  lift r pNorm

theorem primitive_split_sum (r : G.X ⟶ B.carrier.X)
    (hr : r ≫ B.ι.hom.hom = clearedProjector G H pNorm pBack d) :
    primitiveComplementSplit G H pNorm B r ≫
      primitiveComplementSum G H pBack B = (𝟙 G.X)^d := by
  unfold primitiveComplementSplit primitiveComplementSum
  rw [MonObj.comp_mul, ← Category.assoc, lift_fst, ← Category.assoc, lift_snd, hr]
  exact clearedProjector_plus_old G H pNorm pBack d

/-- The sum morphism for the very same closed primitive image is
surjective because multiplication by d factors through it. -/
theorem primitive_complement_sum_surjective [IsAbelianVariety L G.X]
    (hd : d ≠ 0)
    (e : imageObject G (clearedProjector G H pNorm pBack d) ≅ B.carrier.X)
    (he : imageInclusion G (clearedProjector G H pNorm pBack d) =
      e.hom ≫ B.ι.hom.hom) :
    Surjective (primitiveComplementSum G H pBack B).left := by
  let r := imageProjection G (clearedProjector G H pNorm pBack d) ≫ e.hom
  have hr : r ≫ B.ι.hom.hom = clearedProjector G H pNorm pBack d := by
    dsimp [r]
    rw [Category.assoc, ← he, projection_comp_inclusion]
  have h := primitive_split_sum G H pNorm pBack d B r hr
  have hs : Surjective (primitiveComplementSplit G H pNorm B r ≫
      primitiveComplementSum G H pBack B).left := by
    rw [h]
    exact (multiplication_isogeny_charZero G.X d hd).2
  rcases hs with ⟨hs⟩
  constructor
  intro y
  obtain ⟨z,hz⟩ := hs y
  refine ⟨(primitiveComplementSplit G H pNorm B r).left z, ?_⟩
  exact hz

end
end PaperIIExternal.PrimitiveJacobian

#print axioms PaperIIExternal.PrimitiveJacobian.multiplication_isogeny_charZero
#print axioms PaperIIExternal.PrimitiveJacobian.clearedProjector_kills_old
#print axioms PaperIIExternal.PrimitiveJacobian.primitiveComplementSum
#print axioms PaperIIExternal.PrimitiveJacobian.primitiveComplementSplit
#print axioms PaperIIExternal.PrimitiveJacobian.primitive_split_sum
#print axioms PaperIIExternal.PrimitiveJacobian.primitive_complement_sum_surjective
