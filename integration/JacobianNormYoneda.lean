import RelativePicardZeroMaps
import Mordell.Jacobian.Basic

/-! Transfer the exact Picard-zero transformations through the actual
Jacobian representation, using the global rational section of each
Dickson curve to prove the representing transformation is an iso. -/
open CategoryTheory AlgebraicGeometry Opposite
open Faltings
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u

section Yoneda
variable {L : Type u} [Field L] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
variable [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]
variable (JX : Jacobian L sX) (JY : Jacobian L sY)
variable (σX : Spec (.of L) ⟶ X) (hσX : σX ≫ sX = 𝟙 _)
variable (σY : Spec (.of L) ⟶ Y) (hσY : σY ≫ sY = 𝟙 _)

def pointedJacobianIso : relativePicZeroFunctor L sX ⋙ forget AddCommGrpCat ≅ yoneda.obj JX.J := by
  letI : ∀ T, IsIso (JX.ι.app T) := fun T =>
    JX.isIso_app T.unop ⟨Over.homMk (T.unop.hom ≫ σX) (by simp [Category.assoc, hσX])⟩
  letI : IsIso JX.ι := NatIso.isIso_of_isIso_app JX.ι
  exact asIso JX.ι

def representedPicZeroMap (F : relativePicZeroFunctor L sX ⟶ relativePicZeroFunctor L sY) :
    JX.J ⟶ JY.J :=
  yonedaEquiv ((pointedJacobianIso sX JX σX hσX).inv ≫
    Functor.whiskerRight F (forget AddCommGrpCat) ≫ JY.ι)

theorem representedPicZeroMap_natural
    (F : relativePicZeroFunctor L sX ⟶ relativePicZeroFunctor L sY)
    (T : Over (Spec (.of L))) (a : T ⟶ JX.J) :
    a ≫ representedPicZeroMap sX sY JX JY σX hσX F =
      JY.ι.app (op T) (F.app (op T) ((pointedJacobianIso sX JX σX hσX).inv.app (op T) a)) := by
  let α := (pointedJacobianIso sX JX σX hσX).inv ≫
    Functor.whiskerRight F (forget AddCommGrpCat) ≫ JY.ι
  have h := map_yonedaEquiv α a
  change a ≫ yonedaEquiv α =
    JY.ι.app (op T) (F.app (op T) ((pointedJacobianIso sX JX σX hσX).inv.app (op T) a)) at h
  exact h

theorem representedPicZeroMap_class
    (F : relativePicZeroFunctor L sX ⟶ relativePicZeroFunctor L sY)
    (T : Over (Spec (.of L))) (x : (relativePicZeroFunctor L sX).obj (op T)) :
    JX.ι.app (op T) x ≫ representedPicZeroMap sX sY JX JY σX hσX F =
      JY.ι.app (op T) (F.app (op T) x) := by
  rw [representedPicZeroMap_natural]
  have h := congrArg (fun f => f x) ((pointedJacobianIso sX JX σX hσX).hom_inv_id_app (op T))
  change (pointedJacobianIso sX JX σX hσX).inv.app (op T) (JX.ι.app (op T) x) = x at h
  rw [h]

end Yoneda

section NormPullback
variable {L : Type u} [Field L] [CharZero L] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
variable [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]
variable (q : X ⟶ Y) (hq : q ≫ sY = sX)
variable (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] (hd : 0 < d)
variable (JX : Jacobian L sX) (JY : Jacobian L sY)
variable (σX : Spec (.of L) ⟶ X) (hσX : σX ≫ sX = 𝟙 _)
variable (σY : Spec (.of L) ⟶ Y) (hσY : σY ≫ sY = 𝟙 _)

def jacobianNorm : JX.J ⟶ JY.J :=
  representedPicZeroMap sX sY JX JY σX hσX (picZeroNorm sX sY q hq d hd)

def jacobianPullback : JY.J ⟶ JX.J :=
  representedPicZeroMap sY sX JY JX σY hσY (picZeroPullback sX sY q hq)

theorem jacobian_norm_pullback_class (T : Over (Spec (.of L)))
    (z : (relativePicZeroFunctor L sY).obj (op T)) :
    JY.ι.app (op T) z ≫ jacobianPullback sX sY q hq JX JY σY hσY ≫
      jacobianNorm sX sY q hq d hd JX JY σX hσX =
      JY.ι.app (op T) ((d : ℤ) • z) := by
  rw [← Category.assoc, jacobianPullback, representedPicZeroMap_class,
    jacobianNorm, representedPicZeroMap_class, picZero_norm_pullback]

end NormPullback
end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.pointedJacobianIso
#print axioms PaperIIExternal.RelativeNorm.representedPicZeroMap
#print axioms PaperIIExternal.RelativeNorm.representedPicZeroMap_natural
#print axioms PaperIIExternal.RelativeNorm.representedPicZeroMap_class
#print axioms PaperIIExternal.RelativeNorm.jacobianNorm
#print axioms PaperIIExternal.RelativeNorm.jacobianPullback
#print axioms PaperIIExternal.RelativeNorm.jacobian_norm_pullback_class

namespace PaperIIExternal.RelativeNorm
open CategoryTheory AlgebraicGeometry Opposite Faltings
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group

section PointLaw
variable {L : Type u} [Field L] {X : Scheme.{u}}
variable (s : X ⟶ Spec (.of L)) [IsSmoothProjectiveCurve L s]
variable (J : Jacobian L s)

def jacobianPointHom (T : Over (Spec (.of L))) :
    Multiplicative ((relativePicZeroFunctor L s).obj (op T)) →* (T ⟶ J.J) where
  toFun z := J.ι.app (op T) (Multiplicative.toAdd z)
  map_one' := by
    let e : T ⟶ J.J := J.ι.app (op T) 0
    change e = (1 : T ⟶ J.J)
    have h : e = e * e := by
      have h' := J.map_add (op T) 0 0
      rw [zero_add] at h'
      exact h'
    exact mul_left_cancel (h.symm.trans (mul_one e).symm)
  map_mul' a b := J.map_add (op T) (Multiplicative.toAdd a) (Multiplicative.toAdd b)

theorem jacobian_iota_zsmul (T : Over (Spec (.of L)))
    (z : (relativePicZeroFunctor L s).obj (op T)) (m : ℤ) :
    J.ι.app (op T) (m • z) = (show T ⟶ J.J from J.ι.app (op T) z) ^ m :=
  map_zpow (jacobianPointHom s J T) (Multiplicative.ofAdd z) m

theorem jacobian_iota_representative
    (σ : Spec (.of L) ⟶ X) (hσ : σ ≫ s = 𝟙 _)
    (T : Over (Spec (.of L))) (a : T ⟶ J.J) :
    J.ι.app (op T) ((pointedJacobianIso s J σ hσ).inv.app (op T) a) = a := by
  have h := congrArg (fun f => f a) ((pointedJacobianIso s J σ hσ).inv_hom_id_app (op T))
  exact h

end PointLaw

section SchemeLaw
variable {L : Type u} [Field L] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
variable [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]
variable (JX : Jacobian L sX) (JY : Jacobian L sY)
variable (σX : Spec (.of L) ⟶ X) (hσX : σX ≫ sX = 𝟙 _)

theorem representedPicZeroMap_mul
    (F : relativePicZeroFunctor L sX ⟶ relativePicZeroFunctor L sY)
    (T : Over (Spec (.of L))) (a b : T ⟶ JX.J) :
    (a * b) ≫ representedPicZeroMap sX sY JX JY σX hσX F =
      (a ≫ representedPicZeroMap sX sY JX JY σX hσX F) *
      (b ≫ representedPicZeroMap sX sY JX JY σX hσX F) := by
  let x : (relativePicZeroFunctor L sX).obj (op T) :=
    (pointedJacobianIso sX JX σX hσX).inv.app (op T) a
  let y : (relativePicZeroFunctor L sX).obj (op T) :=
    (pointedJacobianIso sX JX σX hσX).inv.app (op T) b
  have hx : JX.ι.app (op T) x = a := jacobian_iota_representative sX JX σX hσX T a
  have hy : JX.ι.app (op T) y = b := jacobian_iota_representative sX JX σX hσX T b
  calc
    _ = JX.ι.app (op T) (x+y) ≫ representedPicZeroMap sX sY JX JY σX hσX F := by
      have hxy : (show T ⟶ JX.J from JX.ι.app (op T) (x+y)) = a * b := by
        calc
          _ = (show T ⟶ JX.J from JX.ι.app (op T) x) *
              (show T ⟶ JX.J from JX.ι.app (op T) y) := JX.map_add (op T) x y
          _ = a * b := congrArg₂ (fun (v w : T ⟶ JX.J) => v * w) hx hy
      exact congrArg (fun v : T ⟶ JX.J =>
        v ≫ representedPicZeroMap sX sY JX JY σX hσX F) hxy.symm
    _ = JY.ι.app (op T) (F.app (op T) (x+y)) :=
      representedPicZeroMap_class sX sY JX JY σX hσX F T (x+y)
    _ = (show T ⟶ JY.J from JY.ι.app (op T) (F.app (op T) x)) *
      (show T ⟶ JY.J from JY.ι.app (op T) (F.app (op T) y)) := by
      let f : ((relativePicZeroFunctor L sX).obj (op T)) →+
          ((relativePicZeroFunctor L sY).obj (op T)) := (F.app (op T)).hom
      have hF : F.app (op T) (x+y) =
          F.app (op T) x + F.app (op T) y := by
        change f (x+y) = f x + f y
        exact f.map_add x y
      calc
        _ = JY.ι.app (op T) (F.app (op T) x + F.app (op T) y) :=
          congrArg (fun z : (relativePicZeroFunctor L sY).obj (op T) => JY.ι.app (op T) z) hF
        _ = _ := JY.map_add (op T) (F.app (op T) x) (F.app (op T) y)
    _ = _ := by
      rw [← representedPicZeroMap_class sX sY JX JY σX hσX F T x,
        ← representedPicZeroMap_class sX sY JX JY σX hσX F T y, hx, hy]

variable [CharZero L]
variable (q : X ⟶ Y) (hq : q ≫ sY = sX)
variable (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] (hd : 0 < d)
variable (σY : Spec (.of L) ⟶ Y) (hσY : σY ≫ sY = 𝟙 _)

theorem jacobian_norm_pullback_multiplication :
    jacobianPullback sX sY q hq JX JY σY hσY ≫
      jacobianNorm sX sY q hq d hd JX JY σX hσX =
        (𝟙 JY.J) ^ (d : ℤ) := by
  let z : (relativePicZeroFunctor L sY).obj (op JY.J) :=
    (pointedJacobianIso sY JY σY hσY).inv.app (op JY.J) (𝟙 JY.J)
  have hz : JY.ι.app (op JY.J) z = 𝟙 JY.J :=
    jacobian_iota_representative sY JY σY hσY JY.J (𝟙 JY.J)
  have h := jacobian_norm_pullback_class sX sY q hq d hd JX JY σX hσX σY hσY JY.J z
  rw [hz, Category.id_comp, jacobian_iota_zsmul, hz] at h
  exact h

/-- Keep the two actual represented morphisms and their verified relation
together. A specialization can project the proof instead of comparing
independently elaborated copies of the dependent curve expressions. -/
def jacobianNormPullbackPair :
    {m : (JY.J ⟶ JX.J) × (JX.J ⟶ JY.J) //
      m.1 ≫ m.2 = (𝟙 JY.J) ^ (d : ℤ)} :=
  ⟨(jacobianPullback sX sY q hq JX JY σY hσY,
     jacobianNorm sX sY q hq d hd JX JY σX hσX),
    jacobian_norm_pullback_multiplication sX sY JX JY σX hσX
      q hq d hd σY hσY⟩

end SchemeLaw
end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.jacobianPointHom
#print axioms PaperIIExternal.RelativeNorm.jacobian_iota_zsmul
#print axioms PaperIIExternal.RelativeNorm.jacobian_iota_representative
#print axioms PaperIIExternal.RelativeNorm.representedPicZeroMap_mul
#print axioms PaperIIExternal.RelativeNorm.jacobian_norm_pullback_multiplication

#print axioms PaperIIExternal.RelativeNorm.jacobianNormPullbackPair
