import RelativePicardNormBaseChange
import StacksFrontier.AlgebraicGeometry.PicardScheme.BaseChangePullback

/-! The relative Picard norm on the actual fppf Picard presheaf and its
sheafification. The maps use the canonical determinant norm, not an
abstractly assumed natural transformation. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.SheafOfModules Stacks.PicardFunctor
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u

set_option maxHeartbeats 4000000 in
theorem scheme_pullback_eq_picardHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (c : Y.picardGroup) :
    Stacks.Picard.schemePullbackClass f c = pullbackPicardHom f c := by
  obtain ⟨M,hM,rfl⟩ := exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf c
  letI := hM
  have h1 := Stacks.Picard.pullbackClass_classOf f.toLRSHom.toShHom M hM
  have h2 := pullbackPicardHom_picardClass f M hM
  exact h1.trans h2.symm

variable (B : BigFppfSite.{u}) {X Y S : Scheme.{u}}
  (hX : B.Contains X) (hY : B.Contains Y) (hS : B.Contains S)
  (fX : B.obj hX ⟶ B.obj hS) (fY : B.obj hY ⟶ B.obj hS)
  (q : X ⟶ Y) (hq : q ≫ B.inclusion.map fY = B.inclusion.map fX)
local notation "sx" => B.inclusion.map fX
local notation "sy" => B.inclusion.map fY

/-- The actual curve-map base change at a test object of the big site. -/
def siteCurveMap (T : BigFppfOver B S hS) :
    baseChange B hX hS fX T ⟶ baseChange B hY hS fY T :=
  curveBaseChangeMap sx sy q hq (B.inclusion.map T.hom)

set_option maxHeartbeats 4000000 in
theorem siteCurveMap_fst (T : BigFppfOver B S hS) :
    siteCurveMap B hX hY hS fX fY q hq T ≫ pullback.fst sy (B.inclusion.map T.hom) =
      pullback.fst sx (B.inclusion.map T.hom) ≫ q := by
  exact (curve_baseChange_cartesian sx sy q hq (B.inclusion.map T.hom)).w.symm

set_option maxHeartbeats 4000000 in
theorem siteCurveMap_snd (T : BigFppfOver B S hS) :
    siteCurveMap B hX hY hS fX fY q hq T ≫ pullback.snd sy (B.inclusion.map T.hom) =
      pullback.snd sx (B.inclusion.map T.hom) := by
  unfold siteCurveMap curveBaseChangeMap
  exact (IsPullback.of_hasPullback sy (B.inclusion.map T.hom)).flip.lift_fst _ _ _

set_option maxHeartbeats 4000000 in
theorem siteCurveMap_transition {T U : BigFppfOver B S hS} (a : T ⟶ U) :
    baseChangeMap B hX hS fX a ≫ siteCurveMap B hX hY hS fX fY q hq U =
      siteCurveMap B hX hY hS fX fY q hq T ≫ baseChangeMap B hY hS fY a := by
  have hxf : Stacks.PicardFunctor.baseChangeMap B hX hS fX a ≫
      pullback.fst sx (B.inclusion.map U.hom) =
      pullback.fst sx (B.inclusion.map T.hom) := by
    simp only [Stacks.PicardFunctor.baseChangeMap, pullback.map,
      pullback.lift_fst, Category.comp_id]
  have hyf : Stacks.PicardFunctor.baseChangeMap B hY hS fY a ≫
      pullback.fst sy (B.inclusion.map U.hom) =
      pullback.fst sy (B.inclusion.map T.hom) := by
    simp only [Stacks.PicardFunctor.baseChangeMap, pullback.map,
      pullback.lift_fst, Category.comp_id]
  have hxs : Stacks.PicardFunctor.baseChangeMap B hX hS fX a ≫
      pullback.snd sx (B.inclusion.map U.hom) =
      pullback.snd sx (B.inclusion.map T.hom) ≫ B.inclusion.map a.left :=
    pullback.lift_snd _ _ _
  have hys : Stacks.PicardFunctor.baseChangeMap B hY hS fY a ≫
      pullback.snd sy (B.inclusion.map U.hom) =
      pullback.snd sy (B.inclusion.map T.hom) ≫ B.inclusion.map a.left :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · simp only [Category.assoc, siteCurveMap_fst, hyf]
    rw [← Category.assoc, hxf, siteCurveMap_fst]
  · simp only [Category.assoc, siteCurveMap_snd, hxs, hys]
    rw [← Category.assoc, siteCurveMap_snd]

set_option maxHeartbeats 4000000 in
theorem siteCurveMap_transition_cartesian {T U : BigFppfOver B S hS} (a : T ⟶ U) :
    IsPullback (baseChangeMap B hX hS fX a)
      (siteCurveMap B hX hY hS fX fY q hq T)
      (siteCurveMap B hX hY hS fX fY q hq U) (baseChangeMap B hY hS fY a) := by
  refine IsPullback.of_right ?_
    (siteCurveMap_transition B hX hY hS fX fY q hq a)
    (curve_baseChange_cartesian sx sy q hq (B.inclusion.map U.hom))
  have hx : baseChangeMap B hX hS fX a ≫ pullback.fst sx (B.inclusion.map U.hom) =
      pullback.fst sx (B.inclusion.map T.hom) := by
    simp only [Stacks.PicardFunctor.baseChangeMap,pullback.map,pullback.lift_fst,Category.comp_id]
  have hy : baseChangeMap B hY hS fY a ≫ pullback.fst sy (B.inclusion.map U.hom) =
      pullback.fst sy (B.inclusion.map T.hom) := by
    simp only [Stacks.PicardFunctor.baseChangeMap,pullback.map,pullback.lift_fst,Category.comp_id]
  rw [hx,hy]
  exact curve_baseChange_cartesian sx sy q hq (B.inclusion.map T.hom)

variable (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] (hd : 0 < d)

def sitePicardNorm (T : BigFppfOver B S hS) :
    picardAt B hX hS fX T →+ picardAt B hY hS fY T :=
  curveBaseChangePicardNorm sx sy q hq (B.inclusion.map T.hom) d hd

set_option maxHeartbeats 4000000 in
theorem sitePicardNorm_natural {T U : BigFppfOver B S hS} (a : T ⟶ U)
    (c : picardAt B hX hS fX U) :
    picardMap B hY hS fY a (sitePicardNorm B hX hY hS fX fY q hq d hd U c) =
      sitePicardNorm B hX hY hS fX fY q hq d hd T (picardMap B hX hS fX a c) := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (siteCurveMap B hX hY hS fX fY q hq U) d := by
    change Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (curveBaseChangeMap sx sy q hq (B.inclusion.map U.hom)) d
    exact curve_baseChange_rank sx sy q hq (B.inclusion.map U.hom) d
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (siteCurveMap B hX hY hS fX fY q hq T) d := by
    change Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (curveBaseChangeMap sx sy q hq (B.inclusion.map T.hom)) d
    exact curve_baseChange_rank sx sy q hq (B.inclusion.map T.hom) d
  change Stacks.Picard.schemePullbackClass (baseChangeMap B hY hS fY a) _ =
    sitePicardNorm B hX hY hS fX fY q hq d hd T
      (Stacks.Picard.schemePullbackClass (baseChangeMap B hX hS fX a) c)
  rw [scheme_pullback_eq_picardHom,scheme_pullback_eq_picardHom]
  exact canonical_norm_baseChange (siteCurveMap B hX hY hS fX fY q hq U)
    (siteCurveMap B hX hY hS fX fY q hq T)
    (baseChangeMap B hX hS fX a) (baseChangeMap B hY hS fY a) d hd
    (siteCurveMap_transition_cartesian B hX hY hS fX fY q hq a) c

set_option maxHeartbeats 4000000 in
theorem sitePicardNorm_base_class (T : BigFppfOver B S hS)
    (c : ((BigFppfOver.toScheme B S hS).obj T).picardGroup) :
    sitePicardNorm B hX hY hS fX fY q hq d hd T
      (pullbackPicardHom (pullback.snd sx (B.inclusion.map T.hom)) c) =
      (d : ℤ) • pullbackPicardHom (pullback.snd sy (B.inclusion.map T.hom)) c := by
  have hp := congrArg (fun m => pullbackPicardHom m c)
    (siteCurveMap_snd B hX hY hS fX fY q hq T)
  rw [pullbackPicardHom_comp_apply] at hp
  rw [← hp]
  exact curve_baseChange_norm_pullback sx sy q hq (B.inclusion.map T.hom) d hd _

/-- The additive presheaf morphism constructed from the norm on every test scheme. -/
def relativePicardNormPresheaf :
    picardAddPresheaf B hX hS fX ⟶ picardAddPresheaf B hY hS fY where
  app T := AddCommGrpCat.ofHom (sitePicardNorm B hX hY hS fX fY q hq d hd T.unop)
  naturality T U a := by
    ext c
    exact (sitePicardNorm_natural B hX hY hS fX fY q hq d hd a.unop c).symm

/-- The norm on the actual relative Picard functor, by fppf sheafification
in abelian groups. This does not yet assert the degree-zero restriction. -/
def relativePicardNorm :
    picardAddFunctor B hX hS fX ⟶ picardAddFunctor B hY hS fY :=
  sheafifyMap (BigFppfOver.topology B S hS)
    (relativePicardNormPresheaf B hX hY hS fX fY q hq d hd)

theorem relativePicardNorm_unit :
    toPicardAddFunctor B hX hS fX ≫ relativePicardNorm B hX hY hS fX fY q hq d hd =
      relativePicardNormPresheaf B hX hY hS fX fY q hq d hd ≫
        toPicardAddFunctor B hY hS fY :=
  (toSheafify_naturality (BigFppfOver.topology B S hS)
    (relativePicardNormPresheaf B hX hY hS fX fY q hq d hd)).symm

end
end PaperIIExternal.RelativeNorm
#print axioms PaperIIExternal.RelativeNorm.scheme_pullback_eq_picardHom
#print axioms PaperIIExternal.RelativeNorm.siteCurveMap
#print axioms PaperIIExternal.RelativeNorm.siteCurveMap_fst
#print axioms PaperIIExternal.RelativeNorm.siteCurveMap_snd
#print axioms PaperIIExternal.RelativeNorm.siteCurveMap_transition
#print axioms PaperIIExternal.RelativeNorm.siteCurveMap_transition_cartesian
#print axioms PaperIIExternal.RelativeNorm.sitePicardNorm
#print axioms PaperIIExternal.RelativeNorm.sitePicardNorm_natural
#print axioms PaperIIExternal.RelativeNorm.sitePicardNorm_base_class
#print axioms PaperIIExternal.RelativeNorm.relativePicardNormPresheaf
#print axioms PaperIIExternal.RelativeNorm.relativePicardNorm
#print axioms PaperIIExternal.RelativeNorm.relativePicardNorm_unit
