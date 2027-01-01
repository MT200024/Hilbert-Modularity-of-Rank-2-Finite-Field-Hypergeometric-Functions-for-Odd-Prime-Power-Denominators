import Prop15JacobianInvariant

/-! Pullback of the norm of a line bundle on a quadratic cover. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open Stacks.SheafOfModules Stacks.Divisors
open Stacks.Norm (MorphismNormMap)
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section Bundles
variable {X Y : Scheme.{u}} (q : X ⟶ Y) (i : X ⟶ X) (h : i ≫ q = q)

private theorem stable_preimage (U : Y.Opens) (hf : i ≫ q = q) :
    q ⁻¹ᵁ U ≤ i ⁻¹ᵁ (q ⁻¹ᵁ U) := by
  intro x hx
  change q (i x) ∈ U
  rw [← Scheme.Hom.comp_apply, hf]
  exact hx

private theorem restrictRatio (F : X.Modules) {V Z W T : X.Opens} (ht : T ≤ W)
    (hv : W ≤ V) (hz : W ≤ Z) (x : GeneratorSections X.toRingedSpace F V)
    (y : GeneratorSections X.toRingedSpace F Z) :
    generatorRatioUnit F T (generatorRestrict F (ht.trans hv) x)
      (generatorRestrict F (ht.trans hz) y) =
    Units.map (X.presheaf.map (homOfLE ht).op).hom.toMonoidHom
      (generatorRatioUnit F W (generatorRestrict F hv x) (generatorRestrict F hz y)) :=
  (congrArg₂ (generatorRatioUnit F T)
    (generatorRestrict_trans F hv ht x).symm (generatorRestrict_trans F hz ht y).symm).trans
      (generatorRatioUnit_restrict F ht _ _)

/-- Compare transition units on intersections of inverse images of norm charts,
then restrict to arbitrary subopens to construct the global isomorphism. -/
def quadraticLineBundleIso (N : MorphismNormMap q)
    (hn : ∀ (U : Y.Opens) (x : Γ(X, q ⁻¹ᵁ U)),
      q.app U (N.app U x) =
        x * i.appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (stable_preimage q i U h) x)
    (M : X.Modules) (hm : IsInvertible X.presheaf X.ringCatIsSheaf M)
    (hc : HasTrivializingTargetCover q M) :
    (modulePullback q.toLRSHom.toShHom).obj (normInvertible q N M) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj M).obj
          ((modulePullback i.toLRSHom.toShHom).obj M) := by
  classical
  let P := normInvertible q N M
  let D := (modulePullback i.toLRSHom.toShHom).obj M
  let A := (modulePullback q.toLRSHom.toShHom).obj P
  let B := ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj M).obj D
  have hp : IsInvertible Y.presheaf Y.ringCatIsSheaf P :=
    isInvertible_normInvertible q N M hc
  let deckGen (U : Y.Opens) (s : GeneratorSections X.toRingedSpace M (q ⁻¹ᵁ U)) :
      GeneratorSections X.toRingedSpace D (q ⁻¹ᵁ U) :=
    generatorRestrict D (stable_preimage q i U h)
      (pullbackGenerator i M hm (q ⁻¹ᵁ U) s)
  let leftGen (U : Y.Opens) (s : GeneratorSections X.toRingedSpace M (q ⁻¹ᵁ U)) :
      GeneratorSections X.toRingedSpace A (q ⁻¹ᵁ U) :=
    pullbackGenerator q P hp U (normGenerator q N M hc U s)
  let rightGen (U : Y.Opens) (s : GeneratorSections X.toRingedSpace M (q ⁻¹ᵁ U)) :
      GeneratorSections X.toRingedSpace B (q ⁻¹ᵁ U) :=
    tmulGenerator s (deckGen U s)
  have ratio (U : Y.Opens) (s t : GeneratorSections X.toRingedSpace M (q ⁻¹ᵁ U)) :
      generatorRatioUnit B (q ⁻¹ᵁ U) (rightGen U s) (rightGen U t) =
      generatorRatioUnit A (q ⁻¹ᵁ U) (leftGen U s) (leftGen U t) := by
    refine (generatorRatioUnit_tmulGenerator s t (deckGen U s) (deckGen U t)).trans ?_
    refine Eq.trans ?_ (generatorRatioUnit_pullbackGenerator q P hp U
      (normGenerator q N M hc U s) (normGenerator q N M hc U t)).symm
    have hd := generatorRatioUnit_restrict_pullbackGenerator' i M hm
      (stable_preimage q i U h) s t
    have he := generatorRatioUnit_normGenerator q N M hc U s t
    let u := generatorRatioUnit M (q ⁻¹ᵁ U) s t
    refine (congrArg (fun v => u * v) hd).trans ?_
    refine Eq.trans ?_ (congrArg (Units.map (q.app U).hom.toMonoidHom) he).symm
    exact Units.ext (hn U u.val).symm
  have leftRes {U V : Y.Opens} (k : V ≤ U)
      (s : GeneratorSections X.toRingedSpace M (q ⁻¹ᵁ U)) :
      generatorRestrict A ((Opens.map q.base).map (homOfLE k)).le (leftGen U s) =
        leftGen V (generatorRestrict M ((Opens.map q.base).map (homOfLE k)).le s) :=
    (pullbackGenerator_restrict q P hp k (normGenerator q N M hc U s)).trans
      (congrArg (pullbackGenerator q P hp V) (generatorRestrict_normGenerator' q N M hc k s))
  have rightRes {U V : Y.Opens} (k : V ≤ U)
      (s : GeneratorSections X.toRingedSpace M (q ⁻¹ᵁ U)) :
      generatorRestrict B ((Opens.map q.base).map (homOfLE k)).le (rightGen U s) =
        rightGen V (generatorRestrict M ((Opens.map q.base).map (homOfLE k)).le s) := by
    let a : q ⁻¹ᵁ V ≤ q ⁻¹ᵁ U := ((Opens.map q.base).map (homOfLE k)).le
    refine (tmulGenerator_restrict s (deckGen U s) a).trans ?_
    have hd : generatorRestrict D a (deckGen U s) =
        deckGen V (generatorRestrict M a s) := by
      let b := ((Opens.map i.base).map (homOfLE a)).le
      let t := pullbackGenerator i M hm (q ⁻¹ᵁ U) s
      exact (generatorRestrict_trans D (stable_preimage q i U h) a t).trans
        ((generatorRestrict_trans D b (stable_preimage q i V h) t).symm.trans
          (congrArg (generatorRestrict D (stable_preimage q i V h))
            (pullbackGenerator_restrict i M hm a s)))
    exact congrArg (tmulGenerator (generatorRestrict M a s)) hd
  have cov : (⊤ : Y.Opens) ≤ ⨆ j : NormChart q M, j.val := normChart_cover hc
  have covX : (⊤ : X.Opens) ≤ ⨆ j : NormChart q M, q ⁻¹ᵁ (j.val : Y.Opens) := by
    intro x _
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (cov (show q.base x ∈ (⊤ : Y.Opens) from trivial))
    exact Opens.mem_iSup.mpr ⟨j,hj⟩
  refine isoOfChartGenerators A B
    (fun j : NormChart q M => leftGen j.val (normChartSourceGenerator q M j))
    (fun j : NormChart q M => rightGen j.val (normChartSourceGenerator q M j)) ?_ covX
  intro j k T hj hk
  let W : Y.Opens := j.val ⊓ k.val
  have hjw : W ≤ j.val := inf_le_left
  have hkw : W ≤ k.val := inf_le_right
  have ht : T ≤ q ⁻¹ᵁ W := by
    change T ≤ q ⁻¹ᵁ (j.val ⊓ k.val)
    rw [Scheme.Hom.preimage_inf]
    exact le_inf hj hk
  let s := normChartSourceGenerator q M k
  let t := normChartSourceGenerator q M j
  let ak := ((Opens.map q.base).map (homOfLE hkw)).le
  let aj := ((Opens.map q.base).map (homOfLE hjw)).le
  have e : generatorRatioUnit B (q ⁻¹ᵁ W)
      (generatorRestrict B ak (rightGen k.val s)) (generatorRestrict B aj (rightGen j.val t)) =
      generatorRatioUnit A (q ⁻¹ᵁ W)
      (generatorRestrict A ak (leftGen k.val s)) (generatorRestrict A aj (leftGen j.val t)) :=
    (congrArg₂ (generatorRatioUnit B (q ⁻¹ᵁ W)) (rightRes hkw s) (rightRes hjw t)).trans
      ((ratio W (generatorRestrict M ak s) (generatorRestrict M aj t)).trans
        (congrArg₂ (generatorRatioUnit A (q ⁻¹ᵁ W)) (leftRes hkw s) (leftRes hjw t)).symm)
  have restr := congrArg (Units.map (X.presheaf.map (homOfLE ht).op).hom.toMonoidHom) e
  exact (restrictRatio B ht ak aj (rightGen k.val s) (rightGen j.val t)).trans
    (restr.trans (restrictRatio A ht ak aj (leftGen k.val s) (leftGen j.val t)).symm)

/-- Pass from the canonical determinant norm on sections to all
line-bundle classes. Finiteness supplies the cover. -/
theorem quadratic_picard_norm_of_sections
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2]
    (hsq : i ≫ i = 𝟙 X)
    (hn : letI := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree q 2
          ∀ (U : Y.Opens) (x : Γ(X, q ⁻¹ᵁ U)),
            q.app U (Stacks.Norm.normApp q U x) = x * quotientSectionInvolution q i h hsq U x)
    (c : X.picardGroup) :
    pullbackPicardHom q (canonicalPicardNorm q 2 (by decide) c) =
      c + pullbackPicardHom i c := by
  obtain ⟨M,hm,rfl⟩ := exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  letI := hm
  letI := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank q 2
  letI := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree q 2
  let N := (Stacks.Norm.finiteLocallyFreeNormOfRank q 2 (by decide)).val
  let P := normInvertible q N.toMorphismNormMap M
  let D := (modulePullback i.toLRSHom.toShHom).obj M
  have hc := hasTrivializingTargetCover_of_isFinite_of_isInvertible q M hm
  have hp : IsInvertible Y.presheaf Y.ringCatIsSheaf P :=
    isInvertible_normInvertible q N.toMorphismNormMap M hc
  have hd : IsInvertible X.presheaf X.ringCatIsSheaf D :=
    Stacks.RingedSpace.modulePullback_isInvertible _ M
  letI := hd
  have ht := isInvertible_tensorSheaf X.presheaf X.ringCatIsSheaf M D
  have hn' : ∀ (U : Y.Opens) (x : Γ(X, q ⁻¹ᵁ U)),
      q.app U (N.toMorphismNormMap.app U x) =
        x * i.appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (stable_preimage q i U h) x := by
    intro U x
    change q.app U ((Stacks.Norm.finiteLocallyFreeNormOfRank q 2 (by decide)).val.app U x) = _
    rw [Stacks.Norm.finiteLocallyFreeNormOfRank_app]
    exact hn U x
  have H : canonicalPicardNorm q 2 (by decide) (X.picardClass M hm) =
      Y.picardClass P hp := normPicardData_picardMap_picardClass q N M hm
  have hi : pullbackPicardHom i (X.picardClass M hm) = X.picardClass D hd :=
    pullbackPicardHom_picardClass i M hm
  have e : pullbackPicardClass q P hp = X.picardClass M hm + X.picardClass D hd := by
    letI := hp
    refine Eq.trans ?_ (X.picardClass_tensorSheaf M D hm hd ht).symm
    exact (X.picardClass_eq_iff _ _ _ _).mpr
      ⟨quadraticLineBundleIso q i h N.toMorphismNormMap hn' M hm hc⟩
  change pullbackPicardHom q (canonicalPicardNorm q 2 (by decide) (X.picardClass M hm)) =
    X.picardClass M hm + pullbackPicardHom i (X.picardClass M hm)
  rw [H, hi]
  exact (pullbackPicardHom_picardClass q P hp).trans e

end Bundles
end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.quadraticLineBundleIso
#print axioms PaperIIExternal.RelativeNorm.quadratic_picard_norm_of_sections
