import Prop15JacobianInvariant

/-! The symmetric action on the represented Euler Jacobian. Multiplication
of morphisms denotes addition of their values in the group scheme. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Faltings Faltings.relativePicZeroFunctor
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1000000

section
variable {L : Type u} [Field L] [CharZero L] {X : Scheme.{u}}
variable (s : X ⟶ Spec (.of L)) [IsSmoothProjectiveCurve L s]
variable (J : Jacobian L s) (σ : Spec (.of L) ⟶ X) (hσ : σ ≫ s = 𝟙 _)

include σ hσ in
theorem pointed_jacobian_values_commute (A : Over (Spec (.of L))) (a b : A ⟶ J.J) :
    a * b = b * a := by
  let x : (relativePicZeroFunctor L s).obj (op A) :=
    (pointedJacobianIso s J σ hσ).inv.app (op A) a
  let y : (relativePicZeroFunctor L s).obj (op A) :=
    (pointedJacobianIso s J σ hσ).inv.app (op A) b
  have hx : J.ι.app (op A) x = a := jacobian_iota_representative s J σ hσ A a
  have hy : J.ι.app (op A) y = b := jacobian_iota_representative s J σ hσ A b
  calc
    a * b = J.ι.app (op A) (x+y) := by
      exact (congrArg₂ (fun (u v : A ⟶ J.J) => u * v) hx hy).symm.trans
        (J.map_add (op A) x y).symm
    _ = J.ι.app (op A) (y+x) := by rw [add_comm x y]
    _ = b * a := (J.map_add (op A) y x).trans
      (congrArg₂ (fun (u v : A ⟶ J.J) => u * v) hy hx)

/-- A dihedral relation on the curve gives a commuting endomorphism
of its represented Jacobian and preserves all involution-fixed points. -/
theorem jacobian_symmetric_pullback
    (i r t : X ⟶ X) (hi : i ≫ s = s) (hr : r ≫ s = s) (ht : t ≫ s = s)
    (hsq : i ≫ i = 𝟙 X) (hdi : i ≫ r = t ≫ i) :
    let I := jacobianPullback s s i hi J J σ hσ
    let R := jacobianPullback s s r hr J J σ hσ
    let S := jacobianPullback s s t ht J J σ hσ
    (R * S) ≫ I = I ≫ (R * S) ∧
      ∀ (A : Over (Spec (.of L))) (a : A ⟶ J.J), a ≫ I = a →
        (a ≫ (R * S)) ≫ I = a ≫ (R * S) := by
  intro I R S
  have h : R ≫ I = I ≫ S :=
    jacobian_self_pullback_comp_eq s J σ hσ i r t i hi hr ht hi hdi
  have e : I ≫ I = 𝟙 J.J := jacobian_involution_square s i hi J σ hσ hsq
  have h' : S ≫ I = I ≫ R := by
    calc
      _ = (I ≫ I) ≫ S ≫ I := by rw [e, Category.id_comp]
      _ = I ≫ R := by
        rw [Category.assoc, ← Category.assoc I S, ← h, Category.assoc R, e, Category.comp_id]
  have mul : (R * S) ≫ I = (R ≫ I) * (S ≫ I) :=
    representedPicZeroMap_mul s s J J σ hσ (picZeroPullback s s i hi) J.J R S
  have eq : (R * S) ≫ I = I ≫ (R * S) := by
    rw [mul, h, h', MonObj.comp_mul]
    exact pointed_jacobian_values_commute s J σ hσ J.J _ _
  refine ⟨eq, ?_⟩
  intro A a ha
  rw [Category.assoc, eq, ← Category.assoc, ha]
end

open PaperIIExternal.NormalizedEuler

/-- Specialization to the actual Euler rotation and involution. -/
theorem euler_jacobian_symmetric_rotation
    (K : Type u) [Field K] [CharZero K] (xi : K) (n : ℕ) (hn : n ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))] (hx : xi ≠ 0)
    [IsSmoothProjectiveCurve K (eulerProjectiveCurve K xi n hn).obj.obj.hom]
    (J : Jacobian K (eulerProjectiveCurve K xi n hn).obj.obj.hom)
    (σ : Spec (.of K) ⟶ (eulerProjectiveCurve K xi n hn).obj.obj.left)
    (hσ : σ ≫ (eulerProjectiveCurve K xi n hn).obj.obj.hom = 𝟙 _)
    (z : K) (hz : z^n = 1) (h0 : z ≠ 0) :
    let s := (eulerProjectiveCurve K xi n hn).obj.obj.hom
    let i := eulerInvolutionCurveMap K xi n hn hx
    let r := eulerRotationIso K xi n hn z hz h0
    let I := jacobianPullback s s i.hom.hom.left (Over.w i.hom.hom) J J σ hσ
    let R := jacobianPullback s s r.hom.hom.hom.left (Over.w r.hom.hom.hom) J J σ hσ
    let S := jacobianPullback s s r.inv.hom.hom.left (Over.w r.inv.hom.hom) J J σ hσ
    (R * S) ≫ I = I ≫ (R * S) ∧
      ∀ (A : Over (Spec (.of K))) (a : A ⟶ J.J), a ≫ I = a →
        (a ≫ (R * S)) ≫ I = a ≫ (R * S) := by
  intro s i r
  let X := eulerProjectiveCurve K xi n hn
  exact jacobian_symmetric_pullback s J σ hσ
    i.hom.hom.left r.hom.hom.hom.left r.inv.hom.hom.left
    (Over.w i.hom.hom) (Over.w r.hom.hom.hom) (Over.w r.inv.hom.hom)
    (congrArg (fun f : X ⟶ X => f.hom.hom.left)
      (eulerInvolutionCurveMap_square K xi n hn hx))
    (congrArg (fun f : X ⟶ X => f.hom.hom.left)
      (eulerCurve_dihedral K xi n hn hx z hz h0))

end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.pointed_jacobian_values_commute
#print axioms PaperIIExternal.RelativeNorm.jacobian_symmetric_pullback
#print axioms PaperIIExternal.RelativeNorm.euler_jacobian_symmetric_rotation
