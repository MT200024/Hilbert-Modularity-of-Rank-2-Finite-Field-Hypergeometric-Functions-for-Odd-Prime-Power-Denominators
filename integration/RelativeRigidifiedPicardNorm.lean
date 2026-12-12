import ActualGeometricPicardDegreeZero
import RelativePicardNormDescent
import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.RepresentedPicardZero
import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.JacobianParametrization

/-! Work on the exact all-test-scheme base changes used by the represented
rigidified Picard-zero functor. Norm and pullback use the already checked
determinant norm and chosen categorical pullbacks. No postulated Jacobian
map or preservation of degree zero is used. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules Stacks.RigidifiedPicard
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u

section OverMaps
variable {S X Y : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
  (q : X ⟶ Y) (hq : q ≫ sY = sX)

abbrev overCurveMap (T : Over S) : bc sX T ⟶ bc sY T :=
  curveBaseChangeMap sX sY q hq T.hom

theorem overCurveMap_fst (T : Over S) :
    overCurveMap sX sY q hq T ≫ pullback.fst sY T.hom =
      pullback.fst sX T.hom ≫ q :=
  (curve_baseChange_cartesian sX sY q hq T.hom).w.symm

theorem overCurveMap_snd (T : Over S) :
    overCurveMap sX sY q hq T ≫ bcProj sY T = bcProj sX T := by
  unfold overCurveMap curveBaseChangeMap
  exact (IsPullback.of_hasPullback sY T.hom).flip.lift_fst _ _ _

set_option maxHeartbeats 4000000 in
theorem overCurveMap_transition {T U : Over S} (a : T ⟶ U) :
    bcMap sX a ≫ overCurveMap sX sY q hq U =
      overCurveMap sX sY q hq T ≫ bcMap sY a := by
  apply pullback.hom_ext
  · simp only [Category.assoc, overCurveMap_fst, bcMap_fst]
    rw [← Category.assoc, bcMap_fst]
  · simp only [Category.assoc, overCurveMap_snd, bcMap_snd]
    rw [← Category.assoc, overCurveMap_snd]

set_option maxHeartbeats 4000000 in
theorem overCurveMap_cartesian {T U : Over S} (a : T ⟶ U) :
    IsPullback (bcMap sX a) (overCurveMap sX sY q hq T)
      (overCurveMap sX sY q hq U) (bcMap sY a) := by
  refine IsPullback.of_right ?_ (overCurveMap_transition sX sY q hq a)
    (curve_baseChange_cartesian sX sY q hq U.hom)
  rw [bcMap_fst, bcMap_fst]
  exact curve_baseChange_cartesian sX sY q hq T.hom

variable (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] (hd : 0 < d)

abbrev overPicardNorm (T : Over S) : (bc sX T).picardGroup →+ (bc sY T).picardGroup :=
  curveBaseChangePicardNorm sX sY q hq T.hom d hd

set_option maxHeartbeats 4000000 in
theorem overPicardNorm_natural {T U : Over S} (a : T ⟶ U) (c : (bc sX U).picardGroup) :
    Stacks.Picard.schemePullbackClass (bcMap sY a)
        (overPicardNorm sX sY q hq d hd U c) =
      overPicardNorm sX sY q hq d hd T
        (Stacks.Picard.schemePullbackClass (bcMap sX a) c) := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (overCurveMap sX sY q hq U) d :=
    curve_baseChange_rank sX sY q hq U.hom d
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (overCurveMap sX sY q hq T) d :=
    curve_baseChange_rank sX sY q hq T.hom d
  rw [scheme_pullback_eq_picardHom, scheme_pullback_eq_picardHom]
  exact canonical_norm_baseChange (overCurveMap sX sY q hq U)
    (overCurveMap sX sY q hq T) (bcMap sX a) (bcMap sY a) d hd
    (overCurveMap_cartesian sX sY q hq a) c

theorem overPicardPullback_natural {T U : Over S} (a : T ⟶ U)
    (c : (bc sY U).picardGroup) :
    Stacks.Picard.schemePullbackClass (bcMap sX a)
        (pullbackPicardHom (overCurveMap sX sY q hq U) c) =
      pullbackPicardHom (overCurveMap sX sY q hq T)
        (Stacks.Picard.schemePullbackClass (bcMap sY a) c) := by
  rw [← scheme_pullback_eq_picardHom, ← scheme_pullback_eq_picardHom,
    Stacks.Picard.schemePullbackClass_comp, Stacks.Picard.schemePullbackClass_comp,
    overCurveMap_transition sX sY q hq a]

theorem overPicardNorm_pullback (T : Over S) (c : (bc sY T).picardGroup) :
    overPicardNorm sX sY q hq d hd T
      (pullbackPicardHom (overCurveMap sX sY q hq T) c) = (d : ℤ) • c :=
  curve_baseChange_norm_pullback sX sY q hq T.hom d hd c

end OverMaps

section GeometricTest

/-- The two degree homomorphisms are defined using the same representative
of a line-bundle class, not merely equal on divisor classes. -/
theorem represented_degree_agrees {K : Type u} [Field K] {Z : Scheme.{u}}
    (s : Z ⟶ Spec (.of K)) [IsProper s] (h : topologicalKrullDim Z ≤ 1)
    (c : Z.picardGroup) :
    invertibleCurveDegreeHom K s h c = Stacks.Picard.picardDegree s h c := by
  rfl

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- A natural family of additive maps of Picard groups preserves
fibre degree zero: test at the algebraic closure of each residue field.
Naturality is the only compatibility hypothesis; no degree preservation
is assumed. The following applications supply actual norm and pullback. -/
theorem natural_picard_hom_preserves_fibre_degreeZero
    {L : Type u} [Field L] [CharZero L]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
    [IsProper sX] [IsProper sY] [IsCurve L sX] [GeometricallyIrreducible sX] [Smooth sX]
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (dimX : ∀ t, topologicalKrullDim ↥(sX.fiber t) ≤ 1)
    (dimY : ∀ t, topologicalKrullDim ↥(sY.fiber t) ≤ 1)
    (F : ∀ T : Over (Spec (.of L)), (bc sX T).picardGroup →+ (bc sY T).picardGroup)
    (hF : ∀ {T U : Over (Spec (.of L))} (a : T ⟶ U) (c : (bc sX U).picardGroup),
      Stacks.Picard.schemePullbackClass (bcMap sY a) (F U c) =
        F T (Stacks.Picard.schemePullbackClass (bcMap sX a) c))
    (T : Over (Spec (.of L))) (c : (bc sX T).picardGroup)
    (hc : ∀ t : T.left,
      relativeInvertibleDegreeHomAt (bcProj sX T)
        (topologicalKrullDim_fiber_bcProj_le sX dimX T) t c = 0)
    (t : T.left) :
    relativeInvertibleDegreeHomAt (bcProj sY T)
      (topologicalKrullDim_fiber_bcProj_le sY dimY T) t (F T c) = 0 := by
  let K := AlgebraicClosure (T.left.residueField t)
  let p : Spec (.of K) ⟶ T.left :=
    fieldSpecMap (T.left.residueField t) K ≫ T.left.fromSpecResidueField t
  let ψ : CommRingCat.of L ⟶ CommRingCat.of K := Spec.preimage (p ≫ T.hom)
  letI : Algebra L K := ψ.hom.toAlgebra
  letI : CharZero K := Algebra.charZero_of_charZero L K
  let U : Over (Spec (.of L)) := Over.mk (fieldSpecMap L K)
  let a : U ⟶ T := Over.homMk p (by
    change p ≫ T.hom = Spec.map ψ
    exact (Spec.map_preimage _).symm)
  let z : U.left := IsLocalRing.closedPoint K
  have hz : a.left z = t := by
    change p z = t
    change T.left.fromSpecResidueField t (fieldSpecMap (T.left.residueField t) K z) = t
    exact T.left.fromSpecResidueField_apply t _
  have hx := relativeInvertibleDegreeHomAt_schemePullbackClass_of_isPullback
    (bcMap_isPullback_proj sX a)
    (topologicalKrullDim_fiber_bcProj_le sX dimX T)
    (topologicalKrullDim_fiber_bcProj_le sX dimX U) z c
  have hy := relativeInvertibleDegreeHomAt_schemePullbackClass_of_isPullback
    (bcMap_isPullback_proj sY a)
    (topologicalKrullDim_fiber_bcProj_le sY dimY T)
    (topologicalKrullDim_fiber_bcProj_le sY dimY U) z (F T c)
  rw [hz, hc t] at hx
  rw [hz, hF a c] at hy
  have hdimX' : topologicalKrullDim ↥(bc sX U) ≤ 1 :=
    (topologicalKrullDim_baseChange L K _ _ sX (IsPullback.of_hasPullback _ _)).le.trans hX
  have hdimY' : topologicalKrullDim ↥(bc sY U) ≤ 1 :=
    (topologicalKrullDim_baseChange L K _ _ sY (IsPullback.of_hasPullback _ _)).le.trans hY
  rw [relativeInvertibleDegreeHomAt_eq_invertibleCurveDegreeHom _ _ hdimX',
    represented_degree_agrees] at hx
  have h0 : fieldChangeDegree (K := K) sX hX
      (Stacks.Picard.schemePullbackClass (bcMap sX a) c) = 0 := hx
  have h1 := fieldChange_hom_degreeZero sX sY hX hY (F U) _ h0
  rw [relativeInvertibleDegreeHomAt_eq_invertibleCurveDegreeHom _ _ hdimY',
    represented_degree_agrees] at hy
  exact hy.symm.trans h1

end GeometricTest

section Normalize
variable {S X : Scheme.{u}} (s : X ⟶ S) (σ : S ⟶ X) (hσ : σ ≫ s = 𝟙 S)

/-- Additive normalization along the actual section, killing the
base-pulled part of a line-bundle class. -/
def rigidifyPicardHom (T : Over S) : (bc s T).picardGroup →+ (bc s T).picardGroup :=
  AddMonoidHom.id _ - (Stacks.Picard.schemePullbackClassHom (bcProj s T)).comp
    (Stacks.Picard.schemePullbackClassHom (bcSection s σ hσ T))

theorem rigidifyPicardHom_section (T : Over S) (c : (bc s T).picardGroup) :
    Stacks.Picard.schemePullbackClass (bcSection s σ hσ T)
      (rigidifyPicardHom s σ hσ T c) = 0 := by
  change Stacks.Picard.schemePullbackClassHom (bcSection s σ hσ T)
    (c - Stacks.Picard.schemePullbackClass (bcProj s T)
      (Stacks.Picard.schemePullbackClass (bcSection s σ hσ T) c)) = 0
  rw [map_sub]
  change Stacks.Picard.schemePullbackClass (bcSection s σ hσ T) c -
      Stacks.Picard.schemePullbackClass (bcSection s σ hσ T)
        (Stacks.Picard.schemePullbackClass (bcProj s T)
          (Stacks.Picard.schemePullbackClass (bcSection s σ hσ T) c)) = 0
  rw [schemePullbackClass_bcSection_bcProj, sub_self]

theorem rigidifyPicardHom_natural {T U : Over S} (a : T ⟶ U) (c : (bc s U).picardGroup) :
    Stacks.Picard.schemePullbackClass (bcMap s a) (rigidifyPicardHom s σ hσ U c) =
      rigidifyPicardHom s σ hσ T (Stacks.Picard.schemePullbackClass (bcMap s a) c) := by
  change Stacks.Picard.schemePullbackClassHom (bcMap s a)
      (c - Stacks.Picard.schemePullbackClass (bcProj s U)
        (Stacks.Picard.schemePullbackClass (bcSection s σ hσ U) c)) = _
  rw [map_sub]
  change Stacks.Picard.schemePullbackClass (bcMap s a) c -
    Stacks.Picard.schemePullbackClass (bcMap s a)
      (Stacks.Picard.schemePullbackClass (bcProj s U)
        (Stacks.Picard.schemePullbackClass (bcSection s σ hσ U) c)) =
    Stacks.Picard.schemePullbackClass (bcMap s a) c -
    Stacks.Picard.schemePullbackClass (bcProj s T)
      (Stacks.Picard.schemePullbackClass (bcSection s σ hσ T)
        (Stacks.Picard.schemePullbackClass (bcMap s a) c))
  rw [schemePullbackClass_bcProj_natural, schemePullbackClass_bcSection_natural]

-- Properness supplies finite type. Pass the exact parent projection
-- explicitly: global typeclass search on this dependent scheme expression
-- timed out even with a large heartbeat budget.
variable [hp : IsProper s]
variable (dim : ∀ t, topologicalKrullDim ↥(s.fiber t) ≤ 1)
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 4000000 in
theorem rigidifyPicardHom_degree (T : Over S) (c : (bc s T).picardGroup) (t : T.left) :
    relativeInvertibleDegreeHomAt (bcProj s T)
      (@topologicalKrullDim_fiber_bcProj_le X S s
        (@IsProper.toLocallyOfFiniteType X S s hp) dim T) t
      (rigidifyPicardHom s σ hσ T c) =
    relativeInvertibleDegreeHomAt (bcProj s T)
      (@topologicalKrullDim_fiber_bcProj_le X S s
        (@IsProper.toLocallyOfFiniteType X S s hp) dim T) t c := by
  letI : LocallyOfFiniteType s := @IsProper.toLocallyOfFiniteType X S s hp
  change relativeInvertibleDegreeHomAt _ _ t
    (c - Stacks.Picard.schemePullbackClass (bcProj s T)
      (Stacks.Picard.schemePullbackClass (bcSection s σ hσ T) c)) = _
  rw [map_sub, relativeInvertibleDegreeHomAt_schemePullbackClass_self, sub_zero]

end Normalize
end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.overCurveMap
#print axioms PaperIIExternal.RelativeNorm.overCurveMap_fst
#print axioms PaperIIExternal.RelativeNorm.overCurveMap_snd
#print axioms PaperIIExternal.RelativeNorm.overCurveMap_transition
#print axioms PaperIIExternal.RelativeNorm.overCurveMap_cartesian
#print axioms PaperIIExternal.RelativeNorm.overPicardNorm
#print axioms PaperIIExternal.RelativeNorm.overPicardNorm_natural
#print axioms PaperIIExternal.RelativeNorm.overPicardPullback_natural
#print axioms PaperIIExternal.RelativeNorm.overPicardNorm_pullback
#print axioms PaperIIExternal.RelativeNorm.represented_degree_agrees
#print axioms PaperIIExternal.RelativeNorm.natural_picard_hom_preserves_fibre_degreeZero
#print axioms PaperIIExternal.RelativeNorm.rigidifyPicardHom
#print axioms PaperIIExternal.RelativeNorm.rigidifyPicardHom_section
#print axioms PaperIIExternal.RelativeNorm.rigidifyPicardHom_natural
#print axioms PaperIIExternal.RelativeNorm.rigidifyPicardHom_degree
