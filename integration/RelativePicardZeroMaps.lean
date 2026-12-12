import RelativeRigidifiedPicardNorm
import Mordell.Jacobian.PicZeroRigidified

/-! Descend the already verified norm and pullback to the exact quotient
Picard functor represented by Mordell's Jacobian. Classes from the base
are handled explicitly, and no compatibility of rational sections is
needed. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.RigidifiedPicard Stacks.Picard Stacks.SheafOfModules
open Faltings Faltings.relativePicZeroFunctor
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u

section Descend
variable {L : Type u} [Field L] [CharZero L] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
variable [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]
variable (F : ∀ T : Over (Spec (.of L)), (bc sX T).picardGroup →+ (bc sY T).picardGroup)

def smallPicardMap (T : Over (Spec (.of L))) :
    smallOfScheme (bc sX T) →+ smallOfScheme (bc sY T) :=
  (smallEquiv (bc sY T)).symm.toAddMonoidHom.comp
    ((F T).comp (smallEquiv (bc sX T)).toAddMonoidHom)

theorem smallPicardMap_class (T : Over (Spec (.of L))) (z : smallOfScheme (bc sX T)) :
    smallEquiv _ (smallPicardMap sX sY F T z) = F T (smallEquiv _ z) := by
  simp [smallPicardMap]

variable (hF : ∀ {T U : Over (Spec (.of L))} (a : T ⟶ U) (c : (bc sX U).picardGroup),
      schemePullbackClass (bcMap sY a) (F U c) =
        F T (schemePullbackClass (bcMap sX a) c))

include hF

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem smallPicardMap_mem_degreeZero (T : Over (Spec (.of L))) (z : degreeZero sX T) :
    smallPicardMap sX sY F T z.val ∈ degreeZero sY T := by
  letI : Smooth sX := SmoothOfRelativeDimension.smooth 1 sX
  letI : GeometricallyIrreducible sX := inferInstance
  letI : IsCurve L sX := Stacks.Chow.isCurve_of_smoothOfRelativeDimension_one sX
  have hX : topologicalKrullDim X ≤ 1 :=
    topologicalKrullDim_le_one_of_smoothOfRelativeDimension sX
  have hY : topologicalKrullDim Y ≤ 1 :=
    topologicalKrullDim_le_one_of_smoothOfRelativeDimension sY
  apply AddMonoidHom.mem_ker.2
  funext t
  rw [degree_apply, smallPicardMap_class]
  apply natural_picard_hom_preserves_fibre_degreeZero sX sY hX hY
    (topologicalKrullDim_fiber_le_one sX) (topologicalKrullDim_fiber_le_one sY) F hF
  intro v
  have hz := congrFun (AddMonoidHom.mem_ker.1 z.property) v
  rw [degree_apply] at hz
  exact hz

def degreeZeroHom (T : Over (Spec (.of L))) : degreeZero sX T →+ degreeZero sY T :=
  ((smallPicardMap sX sY F T).comp (degreeZero sX T).subtype).codRestrict _
    (smallPicardMap_mem_degreeZero sX sY F hF T)

variable (e : ℤ)
variable (hbase : ∀ (T : Over (Spec (.of L))) (b : T.left.picardGroup),
    F T (schemePullbackClass (bcProj sX T) b) =
      e • schemePullbackClass (bcProj sY T) b)

set_option maxHeartbeats 6000000 in
include hbase in
theorem degreeZeroHom_mem_baseClasses (T : Over (Spec (.of L))) :
    baseClasses sX T ≤ (baseClasses sY T).comap (degreeZeroHom sX sY F hF T) := by
  intro z hz
  obtain ⟨b,hb⟩ := AddSubgroup.mem_addSubgroupOf.1 hz
  change smallSchemePullbackClassHom (bcProj sX T) b = z.val at hb
  change degreeZeroHom sX sY F hF T z ∈ baseClasses sY T
  apply AddSubgroup.mem_addSubgroupOf.2
  refine ⟨e • b, ?_⟩
  change smallSchemePullbackClassHom (bcProj sY T) (e • b) =
    smallPicardMap sX sY F T z.val
  apply (smallEquiv (bc sY T)).injective
  rw [map_zsmul, map_zsmul, smallEquiv_smallSchemePullbackClassHom, smallPicardMap_class,
    ← hb, smallEquiv_smallSchemePullbackClassHom, hbase]

def quotientPicardHom (T : Over (Spec (.of L))) :
    (relativePicZeroFunctor L sX).obj (op T) →+
      (relativePicZeroFunctor L sY).obj (op T) :=
  QuotientAddGroup.map (baseClasses sX T) (baseClasses sY T)
    (degreeZeroHom sX sY F hF T) (degreeZeroHom_mem_baseClasses sX sY F hF e hbase T)

theorem quotientPicardHom_mk (T : Over (Spec (.of L))) (z : degreeZero sX T) :
    quotientPicardHom sX sY F hF e hbase T (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (degreeZeroHom sX sY F hF T z) := rfl

set_option maxHeartbeats 8000000 in
theorem degreeZeroHom_natural {T U : Over (Spec (.of L))} (a : T ⟶ U) (z : degreeZero sX U) :
    degreeZeroMap sY a (degreeZeroHom sX sY F hF U z) =
      degreeZeroHom sX sY F hF T (degreeZeroMap sX a z) := by
  apply Subtype.ext
  apply (smallEquiv (bc sY T)).injective
  change smallEquiv _ (smallSchemePullbackClassHom (bcMap sY a)
    (smallPicardMap sX sY F U z.val)) =
      smallEquiv _ (smallPicardMap sX sY F T
        (smallSchemePullbackClassHom (bcMap sX a) z.val))
  rw [smallEquiv_smallSchemePullbackClassHom, smallPicardMap_class, smallPicardMap_class,
    smallEquiv_smallSchemePullbackClassHom, hF]

set_option maxHeartbeats 8000000 in
def quotientPicardNat : relativePicZeroFunctor L sX ⟶ relativePicZeroFunctor L sY where
  app T := AddCommGrpCat.ofHom (quotientPicardHom sX sY F hF e hbase T.unop)
  naturality := by
    intro T U a
    ext z
    -- The input is a quotient class, not a member of degreeZero.
    -- Choose a representative in the exact small Picard model.
    have hs : Function.Surjective (fun w : degreeZero sX T.unop =>
        (QuotientAddGroup.mk' (baseClasses sX T.unop) w :
          (relativePicZeroFunctor L sX).obj T)) :=
      QuotientAddGroup.mk'_surjective (baseClasses sX T.unop)
    obtain ⟨w, rfl⟩ := hs z
    change (QuotientAddGroup.mk' (baseClasses sY U.unop))
        (degreeZeroHom sX sY F hF U.unop (degreeZeroMap sX a.unop w)) =
      (QuotientAddGroup.mk' (baseClasses sY U.unop))
        (degreeZeroMap sY a.unop (degreeZeroHom sX sY F hF T.unop w))
    exact congrArg (QuotientAddGroup.mk' (baseClasses sY U.unop))
      (degreeZeroHom_natural sX sY F hF a.unop w).symm

end Descend

section ActualMaps
variable {L : Type u} [Field L] [CharZero L] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
variable [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]
variable (q : X ⟶ Y) (hq : q ≫ sY = sX)
variable (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] (hd : 0 < d)

theorem overPullback_baseClass (T : Over (Spec (.of L))) (b : T.left.picardGroup) :
    pullbackPicardHom (overCurveMap sX sY q hq T)
      (schemePullbackClass (bcProj sY T) b) =
      schemePullbackClass (bcProj sX T) b := by
  rw [← scheme_pullback_eq_picardHom, schemePullbackClass_comp, overCurveMap_snd]

theorem overNorm_baseClass (T : Over (Spec (.of L))) (b : T.left.picardGroup) :
    overPicardNorm sX sY q hq d hd T (schemePullbackClass (bcProj sX T) b) =
      (d : ℤ) • schemePullbackClass (bcProj sY T) b := by
  rw [← overPullback_baseClass sX sY q hq T b, overPicardNorm_pullback]

def picZeroNorm : relativePicZeroFunctor L sX ⟶ relativePicZeroFunctor L sY :=
  quotientPicardNat sX sY (overPicardNorm sX sY q hq d hd)
    (fun a c => overPicardNorm_natural sX sY q hq d hd a c)
    (d : ℤ) (overNorm_baseClass sX sY q hq d hd)

def picZeroPullback : relativePicZeroFunctor L sY ⟶ relativePicZeroFunctor L sX :=
  quotientPicardNat sY sX (fun T => pullbackPicardHom (overCurveMap sX sY q hq T))
    (fun a c => overPicardPullback_natural sX sY q hq a c)
    1 (fun T b => by rw [one_zsmul]; exact overPullback_baseClass sX sY q hq T b)

set_option maxHeartbeats 12000000 in
theorem picZero_norm_pullback (T : Over (Spec (.of L)))
    (z : (relativePicZeroFunctor L sY).obj (op T)) :
    (picZeroNorm sX sY q hq d hd).app (op T)
      ((picZeroPullback sX sY q hq).app (op T) z) = (d : ℤ) • z := by
  have hs : Function.Surjective (fun w : degreeZero sY T =>
      (QuotientAddGroup.mk' (baseClasses sY T) w :
        (relativePicZeroFunctor L sY).obj (op T))) :=
    QuotientAddGroup.mk'_surjective (baseClasses sY T)
  obtain ⟨w, rfl⟩ := hs z
  let P := degreeZeroHom sY sX
    (fun U => pullbackPicardHom (overCurveMap sX sY q hq U))
    (fun a c => overPicardPullback_natural sX sY q hq a c) T
  let N := degreeZeroHom sX sY (overPicardNorm sX sY q hq d hd)
    (fun a c => overPicardNorm_natural sX sY q hq d hd a c) T
  have h : N (P w) = (d : ℤ) • w := by
    apply Subtype.ext
    apply (smallEquiv (bc sY T)).injective
    change smallEquiv _ (smallPicardMap sX sY
      (overPicardNorm sX sY q hq d hd) T
      (smallPicardMap sY sX (fun U => pullbackPicardHom (overCurveMap sX sY q hq U)) T w.val)) =
      smallEquiv _ ((d : ℤ) • w.val)
    rw [smallPicardMap_class, smallPicardMap_class, map_zsmul, overPicardNorm_pullback]
  change (QuotientAddGroup.mk' (baseClasses sY T)) (N (P w)) =
    (d : ℤ) • (QuotientAddGroup.mk' (baseClasses sY T)) w
  rw [h, map_zsmul]

end ActualMaps
end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.smallPicardMap
#print axioms PaperIIExternal.RelativeNorm.smallPicardMap_class
#print axioms PaperIIExternal.RelativeNorm.smallPicardMap_mem_degreeZero
#print axioms PaperIIExternal.RelativeNorm.degreeZeroHom
#print axioms PaperIIExternal.RelativeNorm.degreeZeroHom_mem_baseClasses
#print axioms PaperIIExternal.RelativeNorm.quotientPicardHom
#print axioms PaperIIExternal.RelativeNorm.quotientPicardHom_mk
#print axioms PaperIIExternal.RelativeNorm.degreeZeroHom_natural
#print axioms PaperIIExternal.RelativeNorm.quotientPicardNat
#print axioms PaperIIExternal.RelativeNorm.overPullback_baseClass
#print axioms PaperIIExternal.RelativeNorm.overNorm_baseClass
#print axioms PaperIIExternal.RelativeNorm.picZeroNorm
#print axioms PaperIIExternal.RelativeNorm.picZeroPullback
#print axioms PaperIIExternal.RelativeNorm.picZero_norm_pullback
