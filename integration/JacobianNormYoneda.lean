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
    whiskerRight F (forget AddCommGrpCat) ≫ JY.ι)

theorem representedPicZeroMap_natural
    (F : relativePicZeroFunctor L sX ⟶ relativePicZeroFunctor L sY)
    (T : Over (Spec (.of L))) (a : T ⟶ JX.J) :
    a ≫ representedPicZeroMap sX sY JX JY σX hσX F =
      JY.ι.app (op T) (F.app (op T) ((pointedJacobianIso sX JX σX hσX).inv.app (op T) a)) := by
  let α := (pointedJacobianIso sX JX σX hσX).inv ≫
    whiskerRight F (forget AddCommGrpCat) ≫ JY.ι
  exact map_yonedaEquiv α a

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
