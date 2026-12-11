import StacksFrontier.AlgebraicGeometry.NormInvertible.BaseChange
import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackPower
import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import StacksFrontier.AlgebraicGeometry.PicardGroup.TensorPower
import StacksFrontier.CategoryTheory.Limits.PullbackChartPasting

/-! Relative norm foundations for Proposition 15. Prove naturality on
actual Picard classes for all cartesian squares, with the canonical
determinant norm, rather than postulating a natural transformation.
Fibre degree preservation and representability are subsequent obligations. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open Stacks.SheafOfModules
open Stacks.Divisors
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u

variable {X Y X' Y' : Scheme.{u}}

/-- The canonical norm of the specified finite locally free morphism.
Finiteness is inferred from its rank, not an independent hypothesis. -/
def canonicalPicardNorm (f : X ⟶ Y) (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d] (hd : 0 < d) :
    X.picardGroup →+ Y.picardGroup := by
  letI := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank f d
  exact (normPicardData f d (Stacks.Norm.finiteLocallyFreeNormOfRank f d hd).val).picardMap

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem canonical_norm_baseChange (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (g : Y' ⟶ Y) (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d]
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f' d] (hd : 0 < d)
    (sq : IsPullback g' f' f g) (c : X.picardGroup) :
    pullbackPicardHom g (canonicalPicardNorm f d hd c) =
      canonicalPicardNorm f' d hd (pullbackPicardHom g' c) := by
  obtain ⟨M,hM,rfl⟩ := exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  letI := hM
  letI := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank f d
  letI := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank f' d
  have hM' : IsInvertible X'.presheaf X'.ringCatIsSheaf
      ((modulePullback g'.toLRSHom.toShHom).obj M) :=
    Stacks.RingedSpace.modulePullback_isInvertible _ M
  -- The representative theorem returns the unbundled picardClass,
  -- whereas pullbackPicardHom_picardClass uses Scheme.picardClass.
  -- Convert by definitional equality, not syntactic rewriting.
  let N := (Stacks.Norm.finiteLocallyFreeNormOfRank f d hd).val
  let N' := (Stacks.Norm.finiteLocallyFreeNormOfRank f' d hd).val
  let M' := (modulePullback g'.toLRSHom.toShHom).obj M
  let P := normInvertible f N.toMorphismNormMap M
  let P' := normInvertible f' N'.toMorphismNormMap M'
  have hP : IsInvertible Y.presheaf Y.ringCatIsSheaf P :=
    isInvertible_normInvertible f N.toMorphismNormMap M
      (hasTrivializingTargetCover_of_isFinite_of_isInvertible f M hM)
  have hP' : IsInvertible Y'.presheaf Y'.ringCatIsSheaf P' :=
    isInvertible_normInvertible f' N'.toMorphismNormMap M'
      (hasTrivializingTargetCover_of_isFinite_of_isInvertible f' M' hM')
  have hleft : canonicalPicardNorm f d hd (X.picardClass M hM) =
      Y.picardClass P hP :=
    normPicardData_picardMap_picardClass f N M hM
  have hright : canonicalPicardNorm f' d hd (X'.picardClass M' hM') =
      Y'.picardClass P' hP' :=
    normPicardData_picardMap_picardClass f' N' M' hM'
  have hp : pullbackPicardHom g' (X.picardClass M hM) = X'.picardClass M' hM' :=
    pullbackPicardHom_picardClass g' M hM
  -- Norm and Divisors each choose a determinant norm. Their choices
  -- need not be definitionally equal. Work with the exact Norm version
  -- used in canonicalPicardNorm, via its sectionwise determinant formula.
  letI : Stacks.Morphisms.IsFiniteLocallyFree f :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f d
  letI : Stacks.Morphisms.IsFiniteLocallyFree f' :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f' d
  have hN : ∀ (U : Y.Opens) (s : Γ(X, f ⁻¹ᵁ U)),
      N'.toMorphismNormMap.app (g ⁻¹ᵁ U)
        (g'.appLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ (g ⁻¹ᵁ U))
          (preimage_le_preimage_of_comp_eq sq.w le_rfl) s) =
      g.app U (N.toMorphismNormMap.app U s) := by
    intro U s
    change (Stacks.Norm.finiteLocallyFreeNormOfRank f' d hd).val.app (g ⁻¹ᵁ U)
        (g'.appLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ (g ⁻¹ᵁ U))
          (preimage_le_preimage_of_comp_eq sq.w le_rfl) s) =
      g.app U ((Stacks.Norm.finiteLocallyFreeNormOfRank f d hd).val.app U s)
    rw [Stacks.Norm.finiteLocallyFreeNormOfRank_app,
      Stacks.Norm.finiteLocallyFreeNormOfRank_app]
    exact Stacks.Norm.normApp_baseChange f f' g' g sq U s
  have hbc : pullbackPicardClass g P hP = Y'.picardClass P' hP' := by
    letI := hP
    exact (Y'.picardClass_eq_iff _ _ _ _).mpr
      ⟨pullbackNormInvertibleIso f f' g' g sq.w N.toMorphismNormMap
        N'.toMorphismNormMap hN M hM
        (hasTrivializingTargetCover_of_isFinite_of_isInvertible f M hM)
        (hasTrivializingTargetCover_of_isFinite_of_isInvertible f' M' hM')⟩
  change pullbackPicardHom g (canonicalPicardNorm f d hd (X.picardClass M hM)) =
    canonicalPicardNorm f' d hd (pullbackPicardHom g' (X.picardClass M hM))
  exact (congrArg (pullbackPicardHom g) hleft).trans
    ((pullbackPicardHom_picardClass g P hP).trans
      (hbc.trans (hright.symm.trans
        (congrArg (canonicalPicardNorm f' d hd) hp).symm)))

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem canonical_norm_pullback_zsmul (f : X ⟶ Y) (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d] (hd : 0 < d)
    (c : Y.picardGroup) :
    canonicalPicardNorm f d hd (pullbackPicardHom f c) = (d : ℤ) • c := by
  letI := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank f d
  obtain ⟨M,hM,rfl⟩ := exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf c
  letI := hM
  have h := hasNormPullbackPower_normPicardData f d
    (Stacks.Norm.finiteLocallyFreeNormOfRank f d hd).val M hM
  have hp : pullbackPicardHom f (Y.picardClass M hM) =
      X.picardClass ((modulePullback f.toLRSHom.toShHom).obj M)
        (isInvertible_modulePullback_of_isInvertible f M hM) :=
    pullbackPicardHom_picardClass f M hM
  change canonicalPicardNorm f d hd (pullbackPicardHom f (Y.picardClass M hM)) =
    (d : ℤ) • Y.picardClass M hM
  exact (congrArg (canonicalPicardNorm f d hd) hp).trans
    (h.trans (picardClass_tensorPower Y.presheaf Y.ringCatIsSheaf M (d : ℤ)))

/-- A specified morphism over S induces the actual map X_T → Y_T. -/
def curveBaseChangeMap {S T : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    (q : X ⟶ Y) (hq : q ≫ sY = sX) (t : T ⟶ S) :
    pullback sX t ⟶ pullback sY t :=
  (IsPullback.of_hasPullback sY t).flip.lift (pullback.snd sX t)
    (pullback.fst sX t ≫ q) (by
      rw [Category.assoc,hq]
      exact (pullback.condition (f := sX) (g := t)).symm)

theorem curve_baseChange_cartesian {S T : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    (q : X ⟶ Y) (hq : q ≫ sY = sX) (t : T ⟶ S) :
    IsPullback (pullback.fst sX t) (curveBaseChangeMap sX sY q hq t)
      q (pullback.fst sY t) := by
  have hW : IsPullback (pullback.fst sX t) (pullback.snd sX t) (q ≫ sY) t := by
    rw [hq]
    exact IsPullback.of_hasPullback sX t
  exact isPullback_chart_into_pullback hW (IsPullback.of_hasPullback sY t)

theorem curve_baseChange_rank {S T : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    (q : X ⟶ Y) (hq : q ≫ sY = sX) (t : T ⟶ S) (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (curveBaseChangeMap sX sY q hq t) d :=
  Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
    (curve_baseChange_cartesian sX sY q hq t)

/-- A norm on the actual base-changed curves, not only on geometric
points. The rank is established by the cartesian square. -/
def curveBaseChangePicardNorm {S T : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    (q : X ⟶ Y) (hq : q ≫ sY = sX) (t : T ⟶ S) (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] (hd : 0 < d) :
    (pullback sX t).picardGroup →+ (pullback sY t).picardGroup := by
  letI := curve_baseChange_rank sX sY q hq t d
  exact canonicalPicardNorm (curveBaseChangeMap sX sY q hq t) d hd

theorem curve_baseChange_norm_natural {S T : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    (q : X ⟶ Y) (hq : q ≫ sY = sX) (t : T ⟶ S) (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] (hd : 0 < d) (c : X.picardGroup) :
    pullbackPicardHom (pullback.fst sY t) (canonicalPicardNorm q d hd c) =
      curveBaseChangePicardNorm sX sY q hq t d hd
        (pullbackPicardHom (pullback.fst sX t) c) := by
  letI := curve_baseChange_rank sX sY q hq t d
  exact canonical_norm_baseChange q (curveBaseChangeMap sX sY q hq t)
    (pullback.fst sX t) (pullback.fst sY t) d hd
    (curve_baseChange_cartesian sX sY q hq t) c

theorem curve_baseChange_norm_pullback {S T : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    (q : X ⟶ Y) (hq : q ≫ sY = sX) (t : T ⟶ S) (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] (hd : 0 < d)
    (c : (pullback sY t).picardGroup) :
    curveBaseChangePicardNorm sX sY q hq t d hd
      (pullbackPicardHom (curveBaseChangeMap sX sY q hq t) c) = (d : ℤ) • c := by
  letI := curve_baseChange_rank sX sY q hq t d
  exact canonical_norm_pullback_zsmul (curveBaseChangeMap sX sY q hq t) d hd c

end
end PaperIIExternal.RelativeNorm
#print axioms PaperIIExternal.RelativeNorm.canonicalPicardNorm
#print axioms PaperIIExternal.RelativeNorm.canonical_norm_baseChange
#print axioms PaperIIExternal.RelativeNorm.canonical_norm_pullback_zsmul
#print axioms PaperIIExternal.RelativeNorm.curveBaseChangeMap
#print axioms PaperIIExternal.RelativeNorm.curve_baseChange_cartesian
#print axioms PaperIIExternal.RelativeNorm.curve_baseChange_rank
#print axioms PaperIIExternal.RelativeNorm.curveBaseChangePicardNorm
#print axioms PaperIIExternal.RelativeNorm.curve_baseChange_norm_natural
#print axioms PaperIIExternal.RelativeNorm.curve_baseChange_norm_pullback
