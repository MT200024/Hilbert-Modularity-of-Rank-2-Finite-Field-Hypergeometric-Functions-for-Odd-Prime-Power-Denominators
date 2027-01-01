import Prop15LineBundle
import Prop15RelativeSection

/-! The universal line bundle comparison for a double cover follows from
nontriviality of the involution at the generic point. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.RigidifiedPicard Stacks.Picard Stacks.SheafOfModules
open Faltings Faltings.relativePicZeroFunctor
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section Transfer
variable {L : Type u} [Field L] [CharZero L] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
variable [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]
variable (q : X ⟶ Y) (hq : q ≫ sY = sX) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2]
variable (i : X ⟶ X) (hi : i ≫ sX = sX)
variable [IsIntegral X]
variable (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X)
    (hsp : i (genericPoint X) ⤳ genericPoint X)
    (hn : X.presheaf.stalkSpecializes hsp ≫ i.stalkMap (genericPoint X) ≠
      𝟙 X.functionField)
variable (JX : Jacobian L sX) (JY : Jacobian L sY)
variable (σX : Spec (.of L) ⟶ X) (hσX : σX ≫ sX = 𝟙 _)
variable (σY : Spec (.of L) ⟶ Y) (hσY : σY ≫ sY = 𝟙 _)

include h hsq hn in
theorem quadratic_picard_norm_on_jacobian (c : (bc sX JX.J).picardGroup) :
    pullbackPicardHom (overCurveMap sX sY q hq JX.J)
        (overPicardNorm sX sY q hq 2 (by decide) JX.J c) =
      c + pullbackPicardHom (overCurveMap sX sX i hi JX.J) c := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (overCurveMap sX sY q hq JX.J) 2 :=
    curve_baseChange_rank sX sY q hq JX.J.hom 2
  obtain ⟨hf,hj,hsections⟩ :=
    quadratic_section_norm_on_jacobian sX sY q hq i hi h hsq hsp hn JX
  exact quadratic_picard_norm_of_sections (overCurveMap sX sY q hq JX.J)
    (overCurveMap sX sX i hi JX.J) hf hj hsections c

include h hsq hn in
theorem global_quadratic_jacobian_transfer :
    jacobianNorm sX sY q hq 2 (by decide) JX JY σX hσX ≫
        jacobianPullback sX sY q hq JX JY σY hσY =
      (𝟙 JX.J) * jacobianPullback sX sX i hi JX JX σX hσX := by
  exact quadratic_jacobian_transfer sX sY q hq i hi JX JY σX hσX σY hσY
    (quadratic_picard_norm_on_jacobian sX sY q hq i hi h hsq hsp hn JX)

end Transfer

section EulerRankProved
open PaperIIExternal.NormalizedEuler
variable (K : Type u) [Field K] [CharZero K] (xi : K) (k : ℕ)
  [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))] (hx : xi ≠ 0)
variable [IsSmoothProjectiveCurve K ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)] [IsSmoothProjectiveCurve K ((dicksonProjectiveModel K xi k hx).obj.obj.hom)]
  (JX : Jacobian K ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom)) (JY : Jacobian K ((dicksonProjectiveModel K xi k hx).obj.obj.hom))
  (σ : Spec (.of K) ⟶ (eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.left)
  (hσ : σ ≫ ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) = 𝟙 _)

/-- Pullback after norm is the sum of identity and the Euler involution
on the represented source Jacobian. The quotient supplies the rank. -/
theorem euler_global_jacobian_pullback_norm :
    letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (((eulerGlobalQuotient K xi k hx).hom.hom)).left 2 :=
        eulerGlobalQuotient_finiteLocallyFree_rank_two K xi k hx
    let τ := σ ≫ (((eulerGlobalQuotient K xi k hx).hom.hom)).left
    let hτ : τ ≫ ((dicksonProjectiveModel K xi k hx).obj.obj.hom) = 𝟙 _ := by
      unfold τ
      rw [Category.assoc,Over.w ((eulerGlobalQuotient K xi k hx).hom.hom),hσ]
    jacobianNorm ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) 2 (by decide) JX JY σ hσ ≫
      jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((dicksonProjectiveModel K xi k hx).obj.obj.hom) (((eulerGlobalQuotient K xi k hx).hom.hom)).left (Over.w ((eulerGlobalQuotient K xi k hx).hom.hom)) JX JY τ hτ =
        (𝟙 JX.J) * jacobianPullback ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) ((eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))).obj.obj.hom) (((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)).left (Over.w ((eulerInvolutionCurveMap K xi (2*k+1) (Nat.succ_ne_zero (2*k)) hx).hom.hom)) JX JX σ hσ := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (((eulerGlobalQuotient K xi k hx).hom.hom)).left 2 :=
    eulerGlobalQuotient_finiteLocallyFree_rank_two K xi k hx
  intro τ hτ
  let X := eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))
  let Y := dicksonProjectiveModel K xi k hx
  let f : X ⟶ Y := eulerGlobalQuotient K xi k hx
  let g : X ⟶ X := eulerInvolutionCurveMap K xi (2*k+1)
    (Nat.succ_ne_zero (2*k)) hx
  let q := f.hom.hom.left
  let i := g.hom.hom.left
  letI : IsCurve K X.obj.obj.hom := X.property.1
  letI : IsDominant i := g.hom.property
  have h : i ≫ q = q := by
    exact congrArg (fun a : X ⟶ Y => a.hom.hom.left)
      (eulerGlobalQuotient_invariant K xi k hx)
  have hsq : i ≫ i = 𝟙 X.obj.obj.left := by
    exact congrArg (fun a : X ⟶ X => a.hom.hom.left)
      (eulerInvolutionCurveMap_square K xi (2*k+1)
        (Nat.succ_ne_zero (2*k)) hx)
  have hsp : i (genericPoint X.obj.obj.left) ⤳ genericPoint X.obj.obj.left := by
    rw [map_genericPoint_of_isDominant i]
  exact global_quadratic_jacobian_transfer X.obj.obj.hom Y.obj.obj.hom q
    (Over.w f.hom.hom) i (Over.w g.hom.hom) h hsq hsp
    (euler_generic_action_nontrivial K xi (2*k+1)
      (Nat.succ_ne_zero (2*k)) hx hsp) JX JY σ hσ τ hτ

/-- Pulling the quotient correspondence back to the Euler Jacobian
recovers the symmetric rotation, using the proved Picard comparison. -/
theorem euler_global_correspondence_intertwining (z : K) (hz : z^(2*k+1) = 1)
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
    let R := jacobianPullback sX sX r.hom.hom.hom.left (Over.w r.hom.hom.hom) JX JX σ hσ
    let S := jacobianPullback sX sX r.inv.hom.hom.left (Over.w r.inv.hom.hom) JX JX σ hσ
    (P ≫ R ≫ N) ≫ P = P ≫ (R * S) := by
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
  let X := eulerProjectiveCurve K xi (2*k+1) (Nat.succ_ne_zero (2*k))
  letI : IsCurve K X.obj.obj.hom := X.property.1
  letI : IsDominant i.hom.hom.left := i.hom.property
  have hsp : i.hom.hom.left (genericPoint X.obj.obj.left) ⤳ genericPoint X.obj.obj.left := by
    rw [map_genericPoint_of_isDominant i.hom.hom.left]
  exact quadratic_quotient_correspondence_intertwining sX sY JX σ hσ q hq JY τ hτ
    i.hom.hom.left r.hom.hom.hom.left r.inv.hom.hom.left
    (Over.w i.hom.hom) (Over.w r.hom.hom.hom) (Over.w r.inv.hom.hom) hf hdi
    (quadratic_picard_norm_on_jacobian sX sY q hq i.hom.hom.left (Over.w i.hom.hom)
      hf hsq hsp (euler_generic_action_nontrivial K xi (2*k+1)
        (Nat.succ_ne_zero (2*k)) hx hsp) JX)

end EulerRankProved
end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.quadratic_picard_norm_on_jacobian
#print axioms PaperIIExternal.RelativeNorm.global_quadratic_jacobian_transfer
#print axioms PaperIIExternal.RelativeNorm.euler_global_jacobian_pullback_norm
#print axioms PaperIIExternal.RelativeNorm.euler_global_correspondence_intertwining
