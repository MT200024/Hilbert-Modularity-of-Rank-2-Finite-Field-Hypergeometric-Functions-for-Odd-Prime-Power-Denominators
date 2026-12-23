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
open scoped CategoryTheory.MonObj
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


set_option maxHeartbeats 6000000 in
/-- The norm vanishes on the actual closed image.  Descend the zero-section
factorization along the schematically dominant image projection, using its
kernel ideal, rather than assuming an epimorphism in the category of schemes. -/
theorem primitive_image_norm_zero [IsAbelianVariety L H.X]
    [IsMonHom pNorm] [IsMonHom pBack]
    (h : pBack ≫ pNorm = (𝟙 H.X)^d)
    (r : G.X ⟶ B.carrier.X) [IsSchemeTheoreticallyDominant r.left]
    (hr : r ≫ B.ι.hom.hom = clearedProjector G H pNorm pBack d) :
    B.ι.hom.hom ≫ pNorm = 1 := by
  let z : 𝟙_ (Over (Spec (.of L))) ⟶ H.X := η[H.X]
  have hz : z.left ≫ H.X.hom = 𝟙 _ := by
    exact Over.w z
  letI : IsClosedImmersion (z.left ≫ H.X.hom) := by
    rw [hz]
    infer_instance
  letI : IsClosedImmersion z.left := IsClosedImmersion.of_comp z.left H.X.hom
  have hpre : r ≫ (B.ι.hom.hom ≫ pNorm) = r ≫ (1 : B.carrier.X ⟶ H.X) := by
    rw [← Category.assoc, hr, clearedProjector_norm_zero G H pNorm pBack d h,
      MonObj.comp_one]
  have hl : r.left ≫ (B.ι.hom.hom ≫ pNorm).left =
      r.left ≫ (1 : B.carrier.X ⟶ H.X).left :=
    congrArg (fun t : G.X ⟶ H.X => t.left) hpre
  have hd₁ : (r.left ≫ (B.ι.hom.hom ≫ pNorm).left).ker =
      (B.ι.hom.hom ≫ pNorm).left.ker := by
    rw [Scheme.Hom.ker_comp, r.left.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  have hd₂ : (r.left ≫ (1 : B.carrier.X ⟶ H.X).left).ker =
      (1 : B.carrier.X ⟶ H.X).left.ker := by
    rw [Scheme.Hom.ker_comp, r.left.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  have hk : z.left.ker ≤ (B.ι.hom.hom ≫ pNorm).left.ker := by
    rw [← hd₁, hl, hd₂, CategoryTheory.Hom.one_def]
    change z.left.ker ≤ (B.carrier.X.hom ≫ z.left).ker
    exact Scheme.Hom.le_ker_comp _ _
  let l := IsClosedImmersion.lift z.left (B.ι.hom.hom ≫ pNorm).left hk
  have hfac : l ≫ z.left = (B.ι.hom.hom ≫ pNorm).left :=
    IsClosedImmersion.lift_fac _ _ _
  have hl' : l = B.carrier.X.hom := by
    calc
      l = l ≫ (z.left ≫ H.X.hom) := by rw [hz, Category.comp_id]
      _ = (B.ι.hom.hom ≫ pNorm).left ≫ H.X.hom := by
        rw [← Category.assoc, hfac]
      _ = B.carrier.X.hom := Over.w _
  apply (Over.forget _).map_injective
  change (B.ι.hom.hom ≫ pNorm).left = (1 : B.carrier.X ⟶ H.X).left
  rw [← hfac, hl', CategoryTheory.Hom.one_def]
  <;> rfl

set_option maxHeartbeats 6000000 in
/-- Product of finite endomorphisms over the same base is finite.
Each whisker is a base change of the corresponding endomorphism. -/
theorem finite_tensor_endomorphisms
    {X Y : Over (Spec (.of L))} (f : X ⟶ X) (g : Y ⟶ Y)
    [IsFinite f.left] [IsFinite g.left] : IsFinite (f ⊗ₘ g).left := by
  have hR : IsPullback (f ▷ Y).left (pullback.fst X.hom Y.hom)
      (pullback.fst X.hom Y.hom) f.left := by
    apply IsPullback.of_right
    · rw [Over.whiskerRight_left_snd, Over.w f]
      exact (IsPullback.of_hasPullback X.hom Y.hom).flip
    · exact Over.whiskerRight_left_fst f
    · exact (IsPullback.of_hasPullback X.hom Y.hom).flip
  have hL : IsPullback (X ◁ g).left (pullback.snd X.hom Y.hom)
      (pullback.snd X.hom Y.hom) g.left := by
    apply IsPullback.of_right
    · rw [Over.whiskerLeft_left_fst, Over.w g]
      exact IsPullback.of_hasPullback X.hom Y.hom
    · exact Over.whiskerLeft_left_snd g
    · exact IsPullback.of_hasPullback X.hom Y.hom
  letI : IsFinite (f ▷ Y).left :=
    MorphismProperty.of_isPullback (P := @IsFinite) hR.flip inferInstance
  letI : IsFinite (X ◁ g).left :=
    MorphismProperty.of_isPullback (P := @IsFinite) hL.flip inferInstance
  rw [MonoidalCategory.tensorHom_def]
  change IsFinite ((f ▷ Y).left ≫ (X ◁ g).left)
  infer_instance

set_option maxHeartbeats 8000000 in
/-- Both complementary factors are actual abelian varieties. The reverse
composition with the image projection is the product of the two multiplication
maps. The separated postcomposition criterion proves finiteness of the sum. -/
theorem primitive_complement_sum_finite
    [IsAbelianVariety L G.X] [IsAbelianVariety L H.X]
    [IsAbelianVariety L B.carrier.X] [IsCommMonObj G.X]
    [IsMonHom pNorm] [IsMonHom pBack]
    (hd : d ≠ 0) (h : pBack ≫ pNorm = (𝟙 H.X)^d)
    (e : imageObject G (clearedProjector G H pNorm pBack d) ≅ B.carrier.X)
    (he : imageInclusion G (clearedProjector G H pNorm pBack d) =
      e.hom ≫ B.ι.hom.hom) :
    IsFinite (primitiveComplementSum G H pBack B).left := by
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
  have hi : i ≫ f = i^d :=
    clearedProjector_on_kernel G H pNorm pBack d i hv
  have hu : pBack ≫ f = 1 :=
    clearedProjector_kills_old G H pNorm pBack d h
  let s := primitiveComplementSum G H pBack B
  let t := primitiveComplementSplit G H pNorm B r
  have hfirst : s ≫ r = fst B.carrier.X H.X ≫ (𝟙 B.carrier.X)^d := by
    apply (cancel_mono i).1
    calc
      (s ≫ r) ≫ i = s ≫ f := by rw [Category.assoc, hr]
      _ = fst B.carrier.X H.X ≫ i^d := by
        dsimp only [s, primitiveComplementSum]
        rw [MonObj.mul_comp, Category.assoc, hi, Category.assoc, hu,
          MonObj.comp_one, _root_.mul_one]
      _ = (fst B.carrier.X H.X ≫ (𝟙 B.carrier.X)^d) ≫ i := by
        rw [Category.assoc, GrpObj.zpow_comp, Category.id_comp]
  have hsecond : s ≫ pNorm = snd B.carrier.X H.X ≫ (𝟙 H.X)^d := by
    dsimp only [s, primitiveComplementSum]
    rw [MonObj.mul_comp, Category.assoc, hv, MonObj.comp_one, Category.assoc, h,
      _root_.one_mul]
  have hreverse : s ≫ t = ((𝟙 B.carrier.X)^d) ⊗ₘ ((𝟙 H.X)^d) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, show t = lift r pNorm from rfl, lift_fst, tensorHom_fst]
      exact hfirst
    · rw [Category.assoc, show t = lift r pNorm from rfl, lift_snd, tensorHom_snd]
      exact hsecond
  letI : IsFinite (((𝟙 B.carrier.X : B.carrier.X ⟶ B.carrier.X)^d).left) :=
    (multiplication_isogeny_charZero B.carrier.X d hd).1
  letI : IsFinite (((𝟙 H.X : H.X ⟶ H.X)^d).left) :=
    (multiplication_isogeny_charZero H.X d hd).1
  letI : IsFinite (s.left ≫ t.left) := by
    change IsFinite (s ≫ t).left
    rw [hreverse]
    exact finite_tensor_endomorphisms _ _
  letI : IsSeparated (t.left ≫ (B.carrier.X ⊗ H.X).hom) := by
    rw [Over.w t]
    infer_instance
  letI : IsSeparated t.left := IsSeparated.of_comp t.left (B.carrier.X ⊗ H.X).hom
  exact IsFinite.of_comp s.left t.left

end
end PaperIIExternal.PrimitiveJacobian

#print axioms PaperIIExternal.PrimitiveJacobian.multiplication_isogeny_charZero
#print axioms PaperIIExternal.PrimitiveJacobian.clearedProjector_kills_old
#print axioms PaperIIExternal.PrimitiveJacobian.primitiveComplementSum
#print axioms PaperIIExternal.PrimitiveJacobian.primitiveComplementSplit
#print axioms PaperIIExternal.PrimitiveJacobian.primitive_split_sum
#print axioms PaperIIExternal.PrimitiveJacobian.primitive_complement_sum_surjective
#print axioms PaperIIExternal.PrimitiveJacobian.primitive_image_norm_zero
#print axioms PaperIIExternal.PrimitiveJacobian.finite_tensor_endomorphisms
#print axioms PaperIIExternal.PrimitiveJacobian.primitive_complement_sum_finite
