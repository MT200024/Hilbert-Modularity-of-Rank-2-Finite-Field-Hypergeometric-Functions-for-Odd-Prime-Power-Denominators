import ActualEulerJacobianTransfer

/-! #15 and #17. Pullback from the global quotient lands in the fixed
part of the Euler Jacobian. Only the equation i ≫ q = q is needed here,
so this does not use the trace formula for line bundles or flatness. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.RigidifiedPicard Stacks.Picard Stacks.SheafOfModules
open Faltings Faltings.relativePicZeroFunctor
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000

section Transfer
variable {L : Type u} [Field L] [CharZero L] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
variable [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]
variable (q : X ⟶ Y) (hq : q ≫ sY = sX)
variable (i : X ⟶ X) (hi : i ≫ sX = sX)

theorem overCurveMap_fixed (h : i ≫ q = q) (T : Over (Spec (.of L))) :
    overCurveMap sX sX i hi T ≫ overCurveMap sX sY q hq T =
    overCurveMap sX sY q hq T := by
  apply pullback.hom_ext
  · rw [Category.assoc, overCurveMap_fst, ← Category.assoc, overCurveMap_fst,
        Category.assoc, h]
  · change (overCurveMap sX sX i hi T ≫ overCurveMap sX sY q hq T) ≫ bcProj sY T =
      overCurveMap sX sY q hq T ≫ bcProj sY T
    simp only [Category.assoc, overCurveMap_snd]

theorem picZero_pullback_fixed (h : i ≫ q = q) (T : Over (Spec (.of L)))
    (z : (relativePicZeroFunctor L sY).obj (op T)) :
    (picZeroPullback sX sX i hi).app (op T)
      ((picZeroPullback sX sY q hq).app (op T) z) =
    (picZeroPullback sX sY q hq).app (op T) z := by
  have hs : Function.Surjective (fun w : degreeZero sY T =>
      (QuotientAddGroup.mk' (baseClasses sY T) w :
        (relativePicZeroFunctor L sY).obj (op T))) :=
    QuotientAddGroup.mk'_surjective (baseClasses sY T)
  obtain ⟨w,rfl⟩ := hs z
  let P := degreeZeroHom sY sX
    (fun U => pullbackPicardHom (overCurveMap sX sY q hq U))
    (fun a c => overPicardPullback_natural sX sY q hq a c) T
  let I := degreeZeroHom sX sX
    (fun U => pullbackPicardHom (overCurveMap sX sX i hi U))
    (fun a c => overPicardPullback_natural sX sX i hi a c) T
  have he : I (P w) = P w := by
    apply Subtype.ext
    apply (smallEquiv (bc sX T)).injective
    change smallEquiv _ (smallPicardMap sX sX
      (fun U => pullbackPicardHom (overCurveMap sX sX i hi U)) T
      (smallPicardMap sY sX (fun U => pullbackPicardHom (overCurveMap sX sY q hq U)) T w.val)) =
      smallEquiv _ (smallPicardMap sY sX
        (fun U => pullbackPicardHom (overCurveMap sX sY q hq U)) T w.val)
    rw [smallPicardMap_class, smallPicardMap_class,
        ← scheme_pullback_eq_picardHom, ← scheme_pullback_eq_picardHom,
        schemePullbackClass_comp, overCurveMap_fixed sX sY q hq i hi h T]
  change (QuotientAddGroup.mk' (baseClasses sX T)) (I (P w)) =
    (QuotientAddGroup.mk' (baseClasses sX T)) (P w)
  rw [he]


/-- An involution over the quotient remains an isomorphism on every
test scheme. The resulting square over the identity is Cartesian. -/
theorem overCurveMap_involution_cartesian (h : i ≫ q = q)
    (hsq : i ≫ i = 𝟙 X) (T : Over (Spec (.of L))) :
    IsPullback (overCurveMap sX sX i hi T) (overCurveMap sX sY q hq T)
      (overCurveMap sX sY q hq T) (𝟙 (bc sY T)) := by
  let j := overCurveMap sX sX i hi T
  have hj : j ≫ j = 𝟙 _ := by
    apply pullback.hom_ext
    · change (overCurveMap sX sX i hi T ≫ overCurveMap sX sX i hi T) ≫
          pullback.fst sX T.hom = (𝟙 _) ≫ pullback.fst sX T.hom
      rw [Category.assoc, overCurveMap_fst, ← Category.assoc, overCurveMap_fst,
          Category.assoc, hsq, Category.comp_id, Category.id_comp]
    · change (overCurveMap sX sX i hi T ≫ overCurveMap sX sX i hi T) ≫
          bcProj sX T = (𝟙 _) ≫ bcProj sX T
      simp only [Category.assoc, overCurveMap_snd, Category.id_comp]
  letI : IsIso j := ⟨⟨j, hj, hj⟩⟩
  let f := overCurveMap sX sY q hq T
  have hf : j ≫ f = f := overCurveMap_fixed sX sY q hq i hi h T
  have sq : CommSq f j (𝟙 (bc sY T)) f := ⟨by rw [Category.comp_id, hf]⟩
  exact (IsPullback.of_vert_isIso sq).flip

variable (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] (hd : 0 < d)

/-- Norm invariance is a consequence of canonical norm base change, not
a hypothesis on Picard classes. -/
theorem overPicardNorm_fixed (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X)
    (T : Over (Spec (.of L))) (c : (bc sX T).picardGroup) :
    overPicardNorm sX sY q hq d hd T
      (pullbackPicardHom (overCurveMap sX sX i hi T) c) =
    overPicardNorm sX sY q hq d hd T c := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (overCurveMap sX sY q hq T) d :=
    curve_baseChange_rank sX sY q hq T.hom d
  have hb := canonical_norm_baseChange
    (overCurveMap sX sY q hq T) (overCurveMap sX sY q hq T)
    (overCurveMap sX sX i hi T) (𝟙 (bc sY T)) d hd
    (overCurveMap_involution_cartesian sX sY q hq i hi h hsq T) c
  have hid : pullbackPicardHom (𝟙 (bc sY T))
      (canonicalPicardNorm (overCurveMap sX sY q hq T) d hd c) =
      canonicalPicardNorm (overCurveMap sX sY q hq T) d hd c := by
    rw [← scheme_pullback_eq_picardHom]
    first | exact schemePullbackClass_id _ _ | simp
  rw [hid] at hb
  exact hb.symm

theorem picZero_norm_fixed (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X)
    (T : Over (Spec (.of L))) (z : (relativePicZeroFunctor L sX).obj (op T)) :
    (picZeroNorm sX sY q hq d hd).app (op T)
      ((picZeroPullback sX sX i hi).app (op T) z) =
    (picZeroNorm sX sY q hq d hd).app (op T) z := by
  have hs : Function.Surjective (fun w : degreeZero sX T =>
      (QuotientAddGroup.mk' (baseClasses sX T) w :
        (relativePicZeroFunctor L sX).obj (op T))) :=
    QuotientAddGroup.mk'_surjective (baseClasses sX T)
  obtain ⟨w,rfl⟩ := hs z
  let I := degreeZeroHom sX sX
    (fun U => pullbackPicardHom (overCurveMap sX sX i hi U))
    (fun a c => overPicardPullback_natural sX sX i hi a c) T
  let N := degreeZeroHom sX sY (overPicardNorm sX sY q hq d hd)
    (fun a c => overPicardNorm_natural sX sY q hq d hd a c) T
  have he : N (I w) = N w := by
    apply Subtype.ext
    apply (smallEquiv (bc sY T)).injective
    change smallEquiv _ (smallPicardMap sX sY
      (overPicardNorm sX sY q hq d hd) T
      (smallPicardMap sX sX (fun U => pullbackPicardHom (overCurveMap sX sX i hi U)) T w.val)) =
      smallEquiv _ (smallPicardMap sX sY
        (overPicardNorm sX sY q hq d hd) T w.val)
    simp only [smallPicardMap_class, overPicardNorm_fixed sX sY q hq i hi d hd h hsq T]
  change (QuotientAddGroup.mk' (baseClasses sY T)) (N (I w)) =
    (QuotientAddGroup.mk' (baseClasses sY T)) (N w)
  rw [he]

variable (JX : Jacobian L sX) (JY : Jacobian L sY)
variable (σX : Spec (.of L) ⟶ X) (hσX : σX ≫ sX = 𝟙 _)
variable (σY : Spec (.of L) ⟶ Y) (hσY : σY ≫ sY = 𝟙 _)

theorem jacobian_pullback_fixed (h : i ≫ q = q) :
    jacobianPullback sX sY q hq JX JY σY hσY ≫
      jacobianPullback sX sX i hi JX JX σX hσX =
    jacobianPullback sX sY q hq JX JY σY hσY := by
  let z : (relativePicZeroFunctor L sY).obj (op JY.J) :=
    (pointedJacobianIso sY JY σY hσY).inv.app (op JY.J) (𝟙 JY.J)
  have hz : JY.ι.app (op JY.J) z = 𝟙 JY.J :=
    jacobian_iota_representative sY JY σY hσY JY.J (𝟙 JY.J)
  have eq : JY.ι.app (op JY.J) z ≫ jacobianPullback sX sY q hq JX JY σY hσY ≫
        jacobianPullback sX sX i hi JX JX σX hσX =
      JY.ι.app (op JY.J) z ≫ jacobianPullback sX sY q hq JX JY σY hσY := by
    unfold jacobianPullback
    rw [← Category.assoc, representedPicZeroMap_class, representedPicZeroMap_class,
        picZero_pullback_fixed sX sY q hq i hi h JY.J z]
  rw [hz, Category.id_comp, Category.id_comp] at eq
  exact eq

/-- The norm is unchanged by the deck involution on the represented
Jacobian, with no reverse norm--pullback identity assumed. -/
theorem jacobian_norm_fixed (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X) :
    jacobianPullback sX sX i hi JX JX σX hσX ≫
      jacobianNorm sX sY q hq d hd JX JY σX hσX =
    jacobianNorm sX sY q hq d hd JX JY σX hσX := by
  let z : (relativePicZeroFunctor L sX).obj (op JX.J) :=
    (pointedJacobianIso sX JX σX hσX).inv.app (op JX.J) (𝟙 JX.J)
  have hz : JX.ι.app (op JX.J) z = 𝟙 JX.J :=
    jacobian_iota_representative sX JX σX hσX JX.J (𝟙 JX.J)
  have eq : JX.ι.app (op JX.J) z ≫ jacobianPullback sX sX i hi JX JX σX hσX ≫
        jacobianNorm sX sY q hq d hd JX JY σX hσX =
      JX.ι.app (op JX.J) z ≫ jacobianNorm sX sY q hq d hd JX JY σX hσX := by
    unfold jacobianPullback jacobianNorm
    rw [← Category.assoc, representedPicZeroMap_class, representedPicZeroMap_class,
        picZero_norm_fixed sX sY q hq i hi d hd h hsq JX.J z]
    exact (representedPicZeroMap_class sX sY JX JY σX hσX
      (picZeroNorm sX sY q hq d hd) JX.J z).symm
  rw [hz, Category.id_comp, Category.id_comp] at eq
  exact eq


/-- The involution on the curve induces an involution on degree-zero
Picard classes, by functoriality of pullback on the actual test scheme. -/
theorem picZero_pullback_involution (hsq : i ≫ i = 𝟙 X)
    (T : Over (Spec (.of L))) (z : (relativePicZeroFunctor L sX).obj (op T)) :
    (picZeroPullback sX sX i hi).app (op T)
      ((picZeroPullback sX sX i hi).app (op T) z) = z := by
  have hj : overCurveMap sX sX i hi T ≫ overCurveMap sX sX i hi T =
      𝟙 (bc sX T) := by
    apply pullback.hom_ext
    · change (overCurveMap sX sX i hi T ≫ overCurveMap sX sX i hi T) ≫
          pullback.fst sX T.hom = (𝟙 _) ≫ pullback.fst sX T.hom
      rw [Category.assoc, overCurveMap_fst, ← Category.assoc, overCurveMap_fst,
          Category.assoc, hsq, Category.comp_id, Category.id_comp]
    · change (overCurveMap sX sX i hi T ≫ overCurveMap sX sX i hi T) ≫
          bcProj sX T = (𝟙 _) ≫ bcProj sX T
      simp only [Category.assoc, overCurveMap_snd, Category.id_comp]
  have hs : Function.Surjective (fun w : degreeZero sX T =>
      (QuotientAddGroup.mk' (baseClasses sX T) w :
        (relativePicZeroFunctor L sX).obj (op T))) :=
    QuotientAddGroup.mk'_surjective (baseClasses sX T)
  obtain ⟨w,rfl⟩ := hs z
  let I := degreeZeroHom sX sX
    (fun U => pullbackPicardHom (overCurveMap sX sX i hi U))
    (fun a c => overPicardPullback_natural sX sX i hi a c) T
  have he : I (I w) = w := by
    apply Subtype.ext
    apply (smallEquiv (bc sX T)).injective
    change smallEquiv _ (smallPicardMap sX sX
      (fun U => pullbackPicardHom (overCurveMap sX sX i hi U)) T
      (smallPicardMap sX sX
        (fun U => pullbackPicardHom (overCurveMap sX sX i hi U)) T w.val)) =
      smallEquiv _ w.val
    rw [smallPicardMap_class, smallPicardMap_class,
        ← scheme_pullback_eq_picardHom, ← scheme_pullback_eq_picardHom,
        schemePullbackClass_comp, hj] <;>
      first | exact schemePullbackClass_id _ _ | simp
  change (QuotientAddGroup.mk' (baseClasses sX T)) (I (I w)) =
    (QuotientAddGroup.mk' (baseClasses sX T)) w
  rw [he]

/-- Yoneda transports the involution identity to the represented
Jacobian, without the reverse norm--pullback formula. -/
theorem jacobian_involution_square (hsq : i ≫ i = 𝟙 X) :
    jacobianPullback sX sX i hi JX JX σX hσX ≫
      jacobianPullback sX sX i hi JX JX σX hσX = 𝟙 JX.J := by
  let z : (relativePicZeroFunctor L sX).obj (op JX.J) :=
    (pointedJacobianIso sX JX σX hσX).inv.app (op JX.J) (𝟙 JX.J)
  have hz : JX.ι.app (op JX.J) z = 𝟙 JX.J :=
    jacobian_iota_representative sX JX σX hσX JX.J (𝟙 JX.J)
  have eq : JX.ι.app (op JX.J) z ≫ jacobianPullback sX sX i hi JX JX σX hσX ≫
        jacobianPullback sX sX i hi JX JX σX hσX =
      JX.ι.app (op JX.J) z := by
    unfold jacobianPullback
    rw [← Category.assoc, representedPicZeroMap_class, representedPicZeroMap_class,
        picZero_pullback_involution sX i hi hsq JX.J z]
  simpa only [hz, Category.id_comp] using eq

end Transfer

section Euler
open PaperIIExternal.NormalizedEuler
variable (K : Type u) [Field K] [CharZero K] (xi : K) (k : ℕ)
  [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))] (hx : xi ≠ 0)
variable [IsSmoothProjectiveCurve K ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)] [IsSmoothProjectiveCurve K ((dicksonProjectiveModel K xi k hx).obj.obj.hom)]
  (JX : Jacobian K ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)) (JY : Jacobian K ((dicksonProjectiveModel K xi k hx).obj.obj.hom))
  (σ : Spec (.of K) ⟶ (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.left)
  (hσ : σ ≫ ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) = 𝟙 _)

theorem euler_jacobian_pullback_fixed :
    let τ := σ ≫ ((eulerGlobalQuotient K xi k hx).hom.hom).left
    let hτ : τ ≫ ((dicksonProjectiveModel K xi k hx).obj.obj.hom) = 𝟙 _ := by
      unfold τ
      rw [Category.assoc, Over.w ((eulerGlobalQuotient K xi k hx).hom.hom), hσ]
    jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom)
      ((eulerGlobalQuotient K xi k hx).hom.hom).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) JX JY τ hτ ≫
      jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)
        ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) JX JX σ hσ =
    jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom)
      ((eulerGlobalQuotient K xi k hx).hom.hom).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) JX JY τ hτ := by
  intro τ hτ
  have h : ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left ≫ ((eulerGlobalQuotient K xi k hx).hom.hom).left = ((eulerGlobalQuotient K xi k hx).hom.hom).left :=
    congrArg (fun f : eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k)) ⟶
        dicksonProjectiveModel K xi k hx => f.hom.hom.left)
      (eulerGlobalQuotient_invariant K xi k hx)
  exact jacobian_pullback_fixed ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom)
    ((eulerGlobalQuotient K xi k hx).hom.hom).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom))
    ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom))
    JX JY σ hσ τ hτ h

/-- Norm invariance on the actual Euler quotient, using the proved deck
relations. Smoothness, pointed Jacobians and rank two remain explicit. -/
theorem euler_jacobian_norm_fixed
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank ((eulerGlobalQuotient K xi k hx).hom.hom).left 2] :
    jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)
      ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) JX JX σ hσ ≫
    jacobianNorm ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)
      ((dicksonProjectiveModel K xi k hx).obj.obj.hom) ((eulerGlobalQuotient K xi k hx).hom.hom).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) 2 (by decide) JX JY σ hσ =
    jacobianNorm ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)
      ((dicksonProjectiveModel K xi k hx).obj.obj.hom) ((eulerGlobalQuotient K xi k hx).hom.hom).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) 2 (by decide) JX JY σ hσ := by
  have h : ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left ≫ ((eulerGlobalQuotient K xi k hx).hom.hom).left = ((eulerGlobalQuotient K xi k hx).hom.hom).left :=
    congrArg (fun f : (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))) ⟶ (dicksonProjectiveModel K xi k hx) => f.hom.hom.left)
      (eulerGlobalQuotient_invariant K xi k hx)
  have hsq : ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left ≫ ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left = 𝟙 _ :=
    congrArg (fun f : (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))) ⟶ (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))) => f.hom.hom.left)
      (eulerInvolutionCurveMap_square K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx)
  exact jacobian_norm_fixed ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)
    ((dicksonProjectiveModel K xi k hx).obj.obj.hom) ((eulerGlobalQuotient K xi k hx).hom.hom).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom))
    ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) 2 (by decide) JX JY σ hσ h hsq


/-- Use the proved rank of the actual quotient in norm invariance. -/
theorem euler_jacobian_norm_fixed_rank_proved :
    letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank ((eulerGlobalQuotient K xi k hx).hom.hom).left 2 :=
      eulerGlobalQuotient_finiteLocallyFree_rank_two K xi k hx
    jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)
      ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) JX JX σ hσ ≫
    jacobianNorm ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)
      ((dicksonProjectiveModel K xi k hx).obj.obj.hom) ((eulerGlobalQuotient K xi k hx).hom.hom).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) 2 (by decide) JX JY σ hσ =
    jacobianNorm ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)
      ((dicksonProjectiveModel K xi k hx).obj.obj.hom) ((eulerGlobalQuotient K xi k hx).hom.hom).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) 2 (by decide) JX JY σ hσ := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank ((eulerGlobalQuotient K xi k hx).hom.hom).left 2 :=
    eulerGlobalQuotient_finiteLocallyFree_rank_two K xi k hx
  exact euler_jacobian_norm_fixed K xi k hx JX JY σ hσ

/-- The actual normalized Euler involution squares to the identity on
the represented Jacobian. This is a prerequisite for the fixed projector. -/
theorem euler_jacobian_involution_square :
    jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) JX JX σ hσ ≫
      jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) JX JX σ hσ = 𝟙 JX.J := by
  have hsq : ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left ≫ ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left = 𝟙 _ :=
    congrArg (fun f : (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))) ⟶
        (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))) => f.hom.hom.left)
      (eulerInvolutionCurveMap_square K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx)
  exact jacobian_involution_square ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) JX σ hσ hsq

end Euler

/-! The two choices of rotation give the same correspondence on the
represented quotient Jacobian. This does not use reverse transfer or
cohomological rank comparison. -/
section RotationCorrespondence
variable {L : Type u} [Field L] [CharZero L] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
variable [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]

theorem overCurveMap_self_comp_eq
    (a b c e : X ⟶ X) (ha : a ≫ sX = sX) (hb : b ≫ sX = sX)
    (hc : c ≫ sX = sX) (he : e ≫ sX = sX)
    (h : a ≫ b = c ≫ e) (T : Over (Spec (.of L))) :
    overCurveMap sX sX a ha T ≫ overCurveMap sX sX b hb T =
      overCurveMap sX sX c hc T ≫ overCurveMap sX sX e he T := by
  apply pullback.hom_ext
  · calc
      _ = pullback.fst sX T.hom ≫ (a ≫ b) := by
        rw [Category.assoc, overCurveMap_fst, ← Category.assoc, overCurveMap_fst,
          Category.assoc]
      _ = pullback.fst sX T.hom ≫ (c ≫ e) := by rw [h]
      _ = _ := by
        symm
        rw [Category.assoc, overCurveMap_fst, ← Category.assoc, overCurveMap_fst,
          Category.assoc]
  · change (overCurveMap sX sX a ha T ≫ overCurveMap sX sX b hb T) ≫ bcProj sX T =
        (overCurveMap sX sX c hc T ≫ overCurveMap sX sX e he T) ≫ bcProj sX T
    simp only [Category.assoc, overCurveMap_snd]

/-- Contravariant composition comparison on the actual relative Picard
functor, by descending the line-bundle pullback comparison to classes. -/
theorem picZero_self_pullback_comp_eq
    (a b c e : X ⟶ X) (ha : a ≫ sX = sX) (hb : b ≫ sX = sX)
    (hc : c ≫ sX = sX) (he : e ≫ sX = sX)
    (h : a ≫ b = c ≫ e) (T : Over (Spec (.of L)))
    (z : (relativePicZeroFunctor L sX).obj (op T)) :
    (picZeroPullback sX sX a ha).app (op T)
      ((picZeroPullback sX sX b hb).app (op T) z) =
    (picZeroPullback sX sX c hc).app (op T)
      ((picZeroPullback sX sX e he).app (op T) z) := by
  have hs : Function.Surjective (fun w : degreeZero sX T =>
      (QuotientAddGroup.mk' (baseClasses sX T) w :
        (relativePicZeroFunctor L sX).obj (op T))) :=
    QuotientAddGroup.mk'_surjective (baseClasses sX T)
  obtain ⟨w,rfl⟩ := hs z
  let M (f : X ⟶ X) (hf : f ≫ sX = sX) := degreeZeroHom sX sX
    (fun U => pullbackPicardHom (overCurveMap sX sX f hf U))
    (fun a' c' => overPicardPullback_natural sX sX f hf a' c') T
  have hm : M a ha (M b hb w) = M c hc (M e he w) := by
    apply Subtype.ext
    apply (smallEquiv (bc sX T)).injective
    change smallEquiv _ (smallPicardMap sX sX
      (fun U => pullbackPicardHom (overCurveMap sX sX a ha U)) T
      (smallPicardMap sX sX
        (fun U => pullbackPicardHom (overCurveMap sX sX b hb U)) T w.val)) =
      smallEquiv _ (smallPicardMap sX sX
        (fun U => pullbackPicardHom (overCurveMap sX sX c hc U)) T
        (smallPicardMap sX sX
          (fun U => pullbackPicardHom (overCurveMap sX sX e he U)) T w.val))
    simp only [smallPicardMap_class, ← scheme_pullback_eq_picardHom,
      schemePullbackClass_comp, overCurveMap_self_comp_eq sX a b c e ha hb hc he h T]
  change (QuotientAddGroup.mk' (baseClasses sX T)) (M a ha (M b hb w)) =
    (QuotientAddGroup.mk' (baseClasses sX T)) (M c hc (M e he w))
  rw [hm]

variable (JX : Jacobian L sX)
variable (σX : Spec (.of L) ⟶ X) (hσX : σX ≫ sX = 𝟙 _)

theorem jacobian_self_pullback_comp_eq
    (a b c e : X ⟶ X) (ha : a ≫ sX = sX) (hb : b ≫ sX = sX)
    (hc : c ≫ sX = sX) (he : e ≫ sX = sX)
    (h : a ≫ b = c ≫ e) :
    jacobianPullback sX sX b hb JX JX σX hσX ≫
      jacobianPullback sX sX a ha JX JX σX hσX =
    jacobianPullback sX sX e he JX JX σX hσX ≫
      jacobianPullback sX sX c hc JX JX σX hσX := by
  let z : (relativePicZeroFunctor L sX).obj (op JX.J) :=
    (pointedJacobianIso sX JX σX hσX).inv.app (op JX.J) (𝟙 JX.J)
  have hz : JX.ι.app (op JX.J) z = 𝟙 JX.J :=
    jacobian_iota_representative sX JX σX hσX JX.J (𝟙 JX.J)
  have ev (f g : X ⟶ X) (hf : f ≫ sX = sX) (hg : g ≫ sX = sX) :
      JX.ι.app (op JX.J) z ≫ jacobianPullback sX sX g hg JX JX σX hσX ≫
        jacobianPullback sX sX f hf JX JX σX hσX =
      JX.ι.app (op JX.J) ((picZeroPullback sX sX f hf).app (op JX.J)
        ((picZeroPullback sX sX g hg).app (op JX.J) z)) := by
    unfold jacobianPullback
    rw [← Category.assoc, representedPicZeroMap_class, representedPicZeroMap_class]
  have eq := congrArg (fun v => JX.ι.app (op JX.J) v)
    (picZero_self_pullback_comp_eq sX a b c e ha hb hc he h JX.J z)
  rw [← ev a b ha hb, ← ev c e hc he, hz, Category.id_comp, Category.id_comp] at eq
  exact eq

variable (q : X ⟶ Y) (hq : q ≫ sY = sX)
variable [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2]
variable (JY : Jacobian L sY)
variable (σY : Spec (.of L) ⟶ Y) (hσY : σY ≫ sY = 𝟙 _)

/-- Equality of the two quotient correspondences follows from the
dihedral relation and the two proved invariance identities. -/
theorem quadratic_quotient_correspondence_inversion
    (i r t : X ⟶ X) (hi : i ≫ sX = sX) (hr : r ≫ sX = sX)
    (ht : t ≫ sX = sX) (hf : i ≫ q = q) (hsq : i ≫ i = 𝟙 X)
    (hdi : i ≫ r = t ≫ i) :
    jacobianPullback sX sY q hq JX JY σY hσY ≫
      jacobianPullback sX sX r hr JX JX σX hσX ≫
      jacobianNorm sX sY q hq 2 (by decide) JX JY σX hσX =
    jacobianPullback sX sY q hq JX JY σY hσY ≫
      jacobianPullback sX sX t ht JX JX σX hσX ≫
      jacobianNorm sX sY q hq 2 (by decide) JX JY σX hσX := by
  let P := jacobianPullback sX sY q hq JX JY σY hσY
  let I := jacobianPullback sX sX i hi JX JX σX hσX
  let R := jacobianPullback sX sX r hr JX JX σX hσX
  let S := jacobianPullback sX sX t ht JX JX σX hσX
  let N := jacobianNorm sX sY q hq 2 (by decide) JX JY σX hσX
  have hP : P ≫ I = P :=
    jacobian_pullback_fixed sX sY q hq i hi JX JY σX hσX σY hσY hf
  have hN : I ≫ N = N :=
    jacobian_norm_fixed sX sY q hq i hi 2 (by decide) JX JY σX hσX hf hsq
  have hRI : R ≫ I = I ≫ S :=
    jacobian_self_pullback_comp_eq sX JX σX hσX i r t i hi hr ht hi hdi
  change P ≫ R ≫ N = P ≫ S ≫ N
  calc
    P ≫ R ≫ N = P ≫ R ≫ I ≫ N := by rw [hN]
    _ = P ≫ I ≫ S ≫ N := by
      rw [← Category.assoc R I N, hRI, Category.assoc I S N]
    _ = P ≫ S ≫ N := by rw [← Category.assoc P I (S ≫ N), hP]

/-- Intertwining the actual quotient correspondence with the symmetric
rotation on the represented Euler Jacobian. This is relative to the
remaining determinant-norm comparison on line-bundle classes; that
comparison is NOT discharged by this declaration. In categorical
composition order this is (q_* r q^*) followed by q^*. -/
theorem quadratic_quotient_correspondence_intertwining
    (i r t : X ⟶ X) (hi : i ≫ sX = sX) (hr : r ≫ sX = sX)
    (ht : t ≫ sX = sX) (hf : i ≫ q = q)
    (hdi : i ≫ r = t ≫ i)
    (bundle : ∀ c : (bc sX JX.J).picardGroup,
      pullbackPicardHom (overCurveMap sX sY q hq JX.J)
        (overPicardNorm sX sY q hq 2 (by decide) JX.J c) =
      c + pullbackPicardHom (overCurveMap sX sX i hi JX.J) c) :
    let P := jacobianPullback sX sY q hq JX JY σY hσY
    let N := jacobianNorm sX sY q hq 2 (by decide) JX JY σX hσX
    let R := jacobianPullback sX sX r hr JX JX σX hσX
    let S := jacobianPullback sX sX t ht JX JX σX hσX
    (P ≫ R ≫ N) ≫ P = P ≫ (R * S) := by
  intro P N R S
  let I := jacobianPullback sX sX i hi JX JX σX hσX
  have hP : P ≫ I = P :=
    jacobian_pullback_fixed sX sY q hq i hi JX JY σX hσX σY hσY hf
  have hRI : R ≫ I = I ≫ S :=
    jacobian_self_pullback_comp_eq sX JX σX hσX i r t i hi hr ht hi hdi
  have hNP : N ≫ P = (𝟙 JX.J) * I :=
    quadratic_jacobian_transfer sX sY q hq i hi JX JY σX hσX σY hσY bundle
  calc
    (P ≫ R ≫ N) ≫ P = P ≫ R ≫ (N ≫ P) := by
      simp only [Category.assoc]
    _ = P ≫ R ≫ ((𝟙 JX.J) * I) := by rw [hNP]
    _ = (P ≫ R) * (P ≫ R ≫ I) := by
      simp only [MonObj.comp_mul, Category.comp_id, Category.assoc]
    _ = (P ≫ R) * (P ≫ S) := by
      rw [hRI, ← Category.assoc P I S, hP]
    _ = P ≫ (R * S) := by rw [MonObj.comp_mul]

end RotationCorrespondence

section ActualRotationCorrespondence
open PaperIIExternal.NormalizedEuler
variable (K : Type u) [Field K] [CharZero K] (xi : K) (k : ℕ)
  [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))] (hx : xi ≠ 0)
variable [IsSmoothProjectiveCurve K ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)]
  [IsSmoothProjectiveCurve K ((dicksonProjectiveModel K xi k hx).obj.obj.hom)]
  (JX : Jacobian K ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom))
  (JY : Jacobian K ((dicksonProjectiveModel K xi k hx).obj.obj.hom))
  (σ : Spec (.of K) ⟶ (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.left)
  (hσ : σ ≫ ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) = 𝟙 _)

/-- Rotation versus inverse rotation on the actual quotient, with
the actual finite locally free rank supplied by the verified theorem.
This is the inversion equality needed for the descent argument, not
itself a descent theorem. -/
theorem euler_quotient_correspondence_inversion (z : K) (hz : z^(2*k+1) = 1)
    (h0 : z ≠ 0) :
    let sX := (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom
    let sY := (dicksonProjectiveModel K xi k hx).obj.obj.hom
    let q := ((eulerGlobalQuotient K xi k hx).hom.hom).left
    let hq := Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)
    let r := eulerRotationIso K xi (2*k+1) (Nat.succ_ne_zero (2*k)) z hz h0
    letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2 :=
      eulerGlobalQuotient_finiteLocallyFree_rank_two K xi k hx
    let τ := σ ≫ q
    let hτ : τ ≫ sY = 𝟙 _ := by
      dsimp [τ, q, sY]
      rw [Category.assoc, Over.w ((eulerGlobalQuotient K xi k hx).hom.hom), hσ]
    let P := jacobianPullback sX sY q hq JX JY τ hτ
    let N := jacobianNorm sX sY q hq 2 (by decide) JX JY σ hσ
    P ≫ jacobianPullback sX sX r.hom.hom.hom.left
      (Over.w r.hom.hom.hom) JX JX σ hσ ≫ N =
    P ≫ jacobianPullback sX sX r.inv.hom.hom.left
      (Over.w r.inv.hom.hom) JX JX σ hσ ≫ N := by
  intro sX sY q hq r
  intro τ hτ P N
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2 :=
    eulerGlobalQuotient_finiteLocallyFree_rank_two K xi k hx
  let i := eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx
  have hf : i.hom.hom.left ≫ q = q :=
    congrArg (fun f : eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k)) ⟶
      dicksonProjectiveModel K xi k hx => f.hom.hom.left)
      (eulerGlobalQuotient_invariant K xi k hx)
  have hsq : i.hom.hom.left ≫ i.hom.hom.left = 𝟙 _ :=
    congrArg (fun f : eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k)) ⟶
      eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k)) => f.hom.hom.left)
      (eulerInvolutionCurveMap_square K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx)
  have hdi : i.hom.hom.left ≫ r.hom.hom.hom.left =
      r.inv.hom.hom.left ≫ i.hom.hom.left :=
    congrArg (fun f : eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k)) ⟶
      eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k)) => f.hom.hom.left)
      (eulerCurve_dihedral K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx z hz h0)
  exact quadratic_quotient_correspondence_inversion sX sY JX σ hσ q hq JY τ hτ
    i.hom.hom.left r.hom.hom.hom.left r.inv.hom.hom.left
    (Over.w i.hom.hom) (Over.w r.hom.hom.hom) (Over.w r.inv.hom.hom) hf hsq hdi
end ActualRotationCorrespondence

end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.overCurveMap_fixed
#print axioms PaperIIExternal.RelativeNorm.picZero_pullback_fixed
#print axioms PaperIIExternal.RelativeNorm.jacobian_pullback_fixed
#print axioms PaperIIExternal.RelativeNorm.euler_jacobian_pullback_fixed

#print axioms PaperIIExternal.RelativeNorm.overCurveMap_involution_cartesian
#print axioms PaperIIExternal.RelativeNorm.overPicardNorm_fixed
#print axioms PaperIIExternal.RelativeNorm.picZero_norm_fixed
#print axioms PaperIIExternal.RelativeNorm.jacobian_norm_fixed
#print axioms PaperIIExternal.RelativeNorm.euler_jacobian_norm_fixed

#print axioms PaperIIExternal.RelativeNorm.picZero_pullback_involution
#print axioms PaperIIExternal.RelativeNorm.jacobian_involution_square
#print axioms PaperIIExternal.RelativeNorm.euler_jacobian_norm_fixed_rank_proved
#print axioms PaperIIExternal.RelativeNorm.euler_jacobian_involution_square

#print axioms PaperIIExternal.RelativeNorm.overCurveMap_self_comp_eq
#print axioms PaperIIExternal.RelativeNorm.picZero_self_pullback_comp_eq
#print axioms PaperIIExternal.RelativeNorm.jacobian_self_pullback_comp_eq
#print axioms PaperIIExternal.RelativeNorm.quadratic_quotient_correspondence_inversion
#print axioms PaperIIExternal.RelativeNorm.euler_quotient_correspondence_inversion

#print axioms PaperIIExternal.RelativeNorm.quadratic_quotient_correspondence_intertwining
