import Prop15GlobalQuotient
import JacobianNormYoneda

/-! Transfer on represented Jacobians. The first identity uses the
finite locally free rank. For the reverse identity it suffices to
compare line bundles after base change to the source Jacobian. -/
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
variable (q : X ⟶ Y) (hq : q ≫ sY = sX) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2]
variable (i : X ⟶ X) (hi : i ≫ sX = sX)

/-- Pass the pullback of the norm from line bundles to degree-zero
classes modulo classes from the base, including the involution term. -/
theorem quadratic_picZero_transfer (T : Over (Spec (.of L)))
    (bundle : ∀ c : (bc sX T).picardGroup,
      pullbackPicardHom (overCurveMap sX sY q hq T)
        (overPicardNorm sX sY q hq 2 (by decide) T c) =
      c + pullbackPicardHom (overCurveMap sX sX i hi T) c)
    (z : (relativePicZeroFunctor L sX).obj (op T)) :
    (picZeroPullback sX sY q hq).app (op T)
      ((picZeroNorm sX sY q hq 2 (by decide)).app (op T) z) =
    z + (picZeroPullback sX sX i hi).app (op T) z := by
  have hs : Function.Surjective (fun w : degreeZero sX T =>
      (QuotientAddGroup.mk' (baseClasses sX T) w :
        (relativePicZeroFunctor L sX).obj (op T))) :=
    QuotientAddGroup.mk'_surjective (baseClasses sX T)
  obtain ⟨w,rfl⟩ := hs z
  let P := degreeZeroHom sY sX
    (fun U => pullbackPicardHom (overCurveMap sX sY q hq U))
    (fun a c => overPicardPullback_natural sX sY q hq a c) T
  let N := degreeZeroHom sX sY (overPicardNorm sX sY q hq 2 (by decide))
    (fun a c => overPicardNorm_natural sX sY q hq 2 (by decide) a c) T
  let I := degreeZeroHom sX sX
    (fun U => pullbackPicardHom (overCurveMap sX sX i hi U))
    (fun a c => overPicardPullback_natural sX sX i hi a c) T
  have h : P (N w) = w + I w := by
    apply Subtype.ext
    apply (smallEquiv (bc sX T)).injective
    change smallEquiv _ (smallPicardMap sY sX
      (fun U => pullbackPicardHom (overCurveMap sX sY q hq U)) T
      (smallPicardMap sX sY (overPicardNorm sX sY q hq 2 (by decide)) T w.val)) =
      smallEquiv _ (w.val + smallPicardMap sX sX
        (fun U => pullbackPicardHom (overCurveMap sX sX i hi U)) T w.val)
    rw [smallPicardMap_class,smallPicardMap_class,map_add,smallPicardMap_class]
    exact bundle _
  change (QuotientAddGroup.mk' (baseClasses sX T)) (P (N w)) =
    (QuotientAddGroup.mk' (baseClasses sX T)) w +
    (QuotientAddGroup.mk' (baseClasses sX T)) (I w)
  rw [h,map_add]

variable (JX : Jacobian L sX) (JY : Jacobian L sY)
variable (σX : Spec (.of L) ⟶ X) (hσX : σX ≫ sX = 𝟙 _)
variable (σY : Spec (.of L) ⟶ Y) (hσY : σY ≫ sY = 𝟙 _)

theorem quadratic_jacobian_transfer
    (bundle : ∀ c : (bc sX JX.J).picardGroup,
      pullbackPicardHom (overCurveMap sX sY q hq JX.J)
        (overPicardNorm sX sY q hq 2 (by decide) JX.J c) =
      c + pullbackPicardHom (overCurveMap sX sX i hi JX.J) c) :
    jacobianNorm sX sY q hq 2 (by decide) JX JY σX hσX ≫
        jacobianPullback sX sY q hq JX JY σY hσY =
      (𝟙 JX.J) * jacobianPullback sX sX i hi JX JX σX hσX := by
  let z : (relativePicZeroFunctor L sX).obj (op JX.J) :=
    (pointedJacobianIso sX JX σX hσX).inv.app (op JX.J) (𝟙 JX.J)
  have hz : JX.ι.app (op JX.J) z = 𝟙 JX.J :=
    jacobian_iota_representative sX JX σX hσX JX.J (𝟙 JX.J)
  have e := quadratic_picZero_transfer sX sY q hq i hi JX.J bundle z
  have h : JX.ι.app (op JX.J) z ≫ jacobianNorm sX sY q hq 2 (by decide) JX JY σX hσX ≫
        jacobianPullback sX sY q hq JX JY σY hσY =
      (show JX.J ⟶ JX.J from JX.ι.app (op JX.J) z) *
        (JX.ι.app (op JX.J) z ≫ jacobianPullback sX sX i hi JX JX σX hσX) := by
    unfold jacobianNorm jacobianPullback
    rw [← Category.assoc,representedPicZeroMap_class,representedPicZeroMap_class,
        representedPicZeroMap_class,e]
    exact JX.map_add (op JX.J) z _
  rw [hz,Category.id_comp,Category.id_comp] at h
  exact h
end Transfer

section Euler
open PaperIIExternal.NormalizedEuler
variable (K : Type u) [Field K] [CharZero K] (xi : K) (k : ℕ)
  [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))] (hx : xi ≠ 0)
local notation "SX" => (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero _)).obj.obj.hom
local notation "SY" => (dicksonProjectiveModel K xi k hx).obj.obj.hom
local notation "Qmap" => (eulerGlobalQuotient K xi k hx).hom.hom
local notation "Imap" => (eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero _) hx).hom.hom
variable [IsSmoothProjectiveCurve K SX] [IsSmoothProjectiveCurve K SY]
  [Stacks.Morphisms.IsFiniteLocallyFreeOfRank (Qmap).left 2]
  (JX : Jacobian K SX) (JY : Jacobian K SY)
  (σ : Spec (.of K) ⟶ (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero _)).obj.obj.left)
  (hσ : σ ≫ SX = 𝟙 _)

/-- The image of a single source section suffices for the two
represented maps. Smoothness, the section, and finite locally free
rank on the normal models are explicit prerequisites. -/
theorem euler_jacobian_norm_pullback :
    let τ := σ ≫ (Qmap).left
    let hτ : τ ≫ SY = 𝟙 _ := by
      unfold τ
      rw [Category.assoc,Over.w Qmap,hσ]
    jacobianPullback SX SY (Qmap).left (Over.w Qmap) JX JY τ hτ ≫
      jacobianNorm SX SY (Qmap).left (Over.w Qmap) 2 (by decide) JX JY σ hσ =
        (𝟙 JY.J) ^ (2 : ℤ) := by
  intro τ hτ
  exact jacobian_norm_pullback_multiplication SX SY JX JY σ hσ
    (Qmap).left (Over.w Qmap) 2 (by decide) τ hτ

/-- The other composite uses the original Euler involution, with
the line bundle norm comparison over the source Jacobian explicit. -/
theorem euler_jacobian_pullback_norm
    (bundle : ∀ c : (bc SX JX.J).picardGroup,
      pullbackPicardHom (overCurveMap SX SY (Qmap).left (Over.w Qmap) JX.J)
        (overPicardNorm SX SY (Qmap).left (Over.w Qmap) 2 (by decide) JX.J c) =
      c + pullbackPicardHom (overCurveMap SX SX (Imap).left (Over.w Imap) JX.J) c) :
    let τ := σ ≫ (Qmap).left
    let hτ : τ ≫ SY = 𝟙 _ := by
      unfold τ
      rw [Category.assoc,Over.w Qmap,hσ]
    jacobianNorm SX SY (Qmap).left (Over.w Qmap) 2 (by decide) JX JY σ hσ ≫
      jacobianPullback SX SY (Qmap).left (Over.w Qmap) JX JY τ hτ =
        (𝟙 JX.J) * jacobianPullback SX SX (Imap).left (Over.w Imap) JX JX σ hσ := by
  intro τ hτ
  exact quadratic_jacobian_transfer SX SY (Qmap).left (Over.w Qmap)
    (Imap).left (Over.w Imap) JX JY σ hσ τ hτ bundle

end Euler
end
end PaperIIExternal.RelativeNorm
#print axioms PaperIIExternal.RelativeNorm.quadratic_picZero_transfer
#print axioms PaperIIExternal.RelativeNorm.quadratic_jacobian_transfer
#print axioms PaperIIExternal.RelativeNorm.euler_jacobian_norm_pullback
#print axioms PaperIIExternal.RelativeNorm.euler_jacobian_pullback_norm
