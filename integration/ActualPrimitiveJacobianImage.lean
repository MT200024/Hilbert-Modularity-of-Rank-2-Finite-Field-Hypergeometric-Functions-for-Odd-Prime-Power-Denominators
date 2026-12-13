import ActualDicksonJacobianMaps
import PrimitiveImageAbelian

/-! Cleared prime-power projector on the actual Dickson Jacobian.
The image is constructed as a closed subgroup scheme, not postulated.
The final comparison with the manuscript's new factor and the isogeny
and Euler normalization still require further correspondence proofs. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open Faltings PaperIIExternal.RelativeNorm PaperIIExternal.PrimitiveSubgroup
open scoped CategoryTheory.MonObj
namespace PaperIIExternal.PrimitiveJacobian
noncomputable section
universe u

section Projector
variable {L : Type u} [Field L]

theorem isMonHom_of_point_mul {A B : Over (Spec (.of L))} [GrpObj A] [GrpObj B]
    (f : A ⟶ B)
    (hf : ∀ (T : Over (Spec (.of L))) (a b : T ⟶ A),
      (a*b) ≫ f = (a ≫ f)*(b ≫ f)) : IsMonHom f := by
  constructor
  · have h := hf (𝟙_ (Over (Spec (.of L)))) 1 1
    rw [one_mul] at h
    have h1 : (1 : (𝟙_ (Over (Spec (.of L)))) ⟶ A) ≫ f = 1 :=
      mul_left_cancel (h.symm.trans (mul_one _).symm)
    calc
      η[A] ≫ f = (1 : (𝟙_ (Over (Spec (.of L)))) ⟶ A) ≫ f :=
        congrArg (fun t => t ≫ f) (MonObj.one_eq_one A)
      _ = 1 := h1
      _ = η[B] := (MonObj.one_eq_one B).symm
  · rw [MonObj.mul_eq_mul A, hf]
    change lift (fst A A ≫ f) (snd A A ≫ f) ≫ μ[B] = (f ⊗ₘ f) ≫ μ[B]
    congr 1
    ext <;> simp only [lift_fst, tensorHom_fst, lift_snd, tensorHom_snd]

variable (G H : Grp (Over (Spec (.of L)))) (pNorm : G.X ⟶ H.X) (pBack : H.X ⟶ G.X)
variable (d : ℤ)

def clearedProjector : G.X ⟶ G.X :=
  (𝟙 G.X)^d / (pNorm ≫ pBack)

theorem clearedProjector_plus_old :
    clearedProjector G H pNorm pBack d * (pNorm ≫ pBack) = (𝟙 G.X)^d := by
  simp [clearedProjector]

variable [IsMonHom pNorm] [IsMonHom pBack]

theorem clearedProjector_isMonHom [IsCommMonObj G.X] :
    IsMonHom (clearedProjector G H pNorm pBack d) := by
  apply isMonHom_of_point_mul
  intro T a b
  simp only [clearedProjector, GrpObj.comp_div, GrpObj.comp_zpow, Category.comp_id,
    ← Category.assoc, MonObj.mul_comp, mul_zpow, mul_div_mul_comm]

theorem clearedProjector_norm_zero (h : pBack ≫ pNorm = (𝟙 H.X)^d) :
    clearedProjector G H pNorm pBack d ≫ pNorm = 1 := by
  rw [clearedProjector, GrpObj.div_comp, GrpObj.zpow_comp, Category.id_comp,
    Category.assoc, h, GrpObj.comp_zpow, Category.comp_id, div_self]

theorem clearedProjector_on_kernel {T : Over (Spec (.of L))} (a : T ⟶ G.X)
    (ha : a ≫ pNorm = 1) :
    a ≫ clearedProjector G H pNorm pBack d = a^d := by
  rw [clearedProjector, GrpObj.comp_div, GrpObj.comp_zpow, Category.comp_id,
    ← Category.assoc, ha, MonObj.one_comp, div_one]

theorem clearedProjector_square (h : pBack ≫ pNorm = (𝟙 H.X)^d) :
    clearedProjector G H pNorm pBack d ≫ clearedProjector G H pNorm pBack d =
      (clearedProjector G H pNorm pBack d)^d :=
  clearedProjector_on_kernel G H pNorm pBack d _
    (clearedProjector_norm_zero G H pNorm pBack d h)

set_option maxHeartbeats 10000000 in
theorem clearedProjector_abelian_image [CharZero L] [IsAbelianVariety L G.X]
    [IsCommMonObj G.X] :
    ∃ B : ClosedSubgroupScheme G,
      ∃ e : imageObject G (clearedProjector G H pNorm pBack d) ≅ B.carrier.X,
        imageInclusion G (clearedProjector G H pNorm pBack d) =
          e.hom ≫ B.ι.hom.hom ∧ IsAbelianVariety L B.carrier.X := by
  let f := clearedProjector G H pNorm pBack d
  letI : IsMonHom f := clearedProjector_isMonHom G H pNorm pBack d
  letI : IsProper (f.left ≫ G.X.hom) := by
    rw [Over.w f]
    infer_instance
  letI : IsProper f.left := IsProper.of_comp f.left G.X.hom
  letI : QuasiCompact f.left := inferInstance
  exact image_abelian_variety_over_charZero G f

end Projector

section ActualJacobian
variable {L : Type u} [Field L] [CharZero L] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
variable [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]
variable (q : X ⟶ Y) (hq : q ≫ sY = sX)
variable (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d] (hd : 0 < d)
variable (JX : Jacobian L sX) (JY : Jacobian L sY)
variable (σX : Spec (.of L) ⟶ X) (hσX : σX ≫ sX = 𝟙 _)
variable (σY : Spec (.of L) ⟶ Y) (hσY : σY ≫ sY = 𝟙 _)

set_option maxHeartbeats 12000000 in
theorem jacobian_cleared_primitive_abelian_image :
    let G : Grp (Over (Spec (.of L))) := Grp.mk JX.J
    let H : Grp (Over (Spec (.of L))) := Grp.mk JY.J
    let f := clearedProjector G H
      (jacobianNorm sX sY q hq d hd JX JY σX hσX)
      (jacobianPullback sX sY q hq JX JY σY hσY) (d : ℤ)
    ∃ B : ClosedSubgroupScheme G,
      ∃ e : imageObject G f ≅ B.carrier.X,
        imageInclusion G f = e.hom ≫ B.ι.hom.hom ∧
        IsAbelianVariety L B.carrier.X := by
  let G : Grp (Over (Spec (.of L))) := Grp.mk JX.J
  let H : Grp (Over (Spec (.of L))) := Grp.mk JY.J
  let N := jacobianNorm sX sY q hq d hd JX JY σX hσX
  let P := jacobianPullback sX sY q hq JX JY σY hσY
  letI : IsAbelianVariety L G.X := JX.isAbelianVariety
  letI : IsCommMonObj G.X := isCommMonObj_of_isProper_of_geometricallyIntegral G.X
  letI : IsMonHom N := by
    apply isMonHom_of_point_mul
    exact representedPicZeroMap_mul sX sY JX JY σX hσX
      (picZeroNorm sX sY q hq d hd)
  letI : IsMonHom P := by
    apply isMonHom_of_point_mul
    exact representedPicZeroMap_mul sY sX JY JX σY hσY
      (picZeroPullback sX sY q hq)
  exact clearedProjector_abelian_image G H N P (d : ℤ)

end ActualJacobian

section Dickson
open PaperIIExternal PaperIIExternal.ActualRank PaperIIClean.Manuscript.ToricGeometry
open Polynomial
variable (L : Type u) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
variable (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
variable (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)
local notation "sX" => gluedCurveStructure L (n*(2*k+1)) g xi hd
local notation "sY" => gluedCurveStructure L n h xi he
local notation "JX" => actualDicksonJacobian L (n*(2*k+1)) g xi hd hs
local notation "JY" => actualDicksonJacobian L n h xi he ht
local notation "q" => actualOldDenominatorMorphism L n k g h xi hd he hs
local notation "hq" => actual_old_denominator_over_base L n k g h xi hd he hs

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem actual_dickson_cleared_primitive_image :
    letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
    letI := dickson_smooth_projective_curve L n h xi he ht
    let G : Grp (Over (Spec (.of L))) := Grp.mk (JX).J
    let H : Grp (Over (Spec (.of L))) := Grp.mk (JY).J
    let f := clearedProjector G H
      (actualDicksonJacobianNorm L n k g h xi hd he hs ht)
      (actualDicksonJacobianPullback L n k g h xi hd he hs ht)
      ((2*k+1 : ℕ) : ℤ)
    ∃ B : ClosedSubgroupScheme G,
      ∃ e : imageObject G f ≅ B.carrier.X,
        imageInclusion G f = e.hom ≫ B.ι.hom.hom ∧
        IsAbelianVariety L B.carrier.X := by
  letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
  letI := dickson_smooth_projective_curve L n h xi he ht
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  have himage := jacobian_cleared_primitive_abelian_image sX sY q hq
    (2*k+1) (by omega) JX JY
    (curveBranchBasePoint L (n*(2*k+1)) g xi hd)
    (curve_branch_base_point_section L (n*(2*k+1)) g xi hd)
    (curveBranchBasePoint L n h xi he)
    (curve_branch_base_point_section L n h xi he)
  dsimp only [actualDicksonJacobianNorm, actualDicksonJacobianPullback,
    actualDicksonJacobianMapPair, jacobianNormPullbackPair]
  exact himage

end Dickson
end
end PaperIIExternal.PrimitiveJacobian

#print axioms PaperIIExternal.PrimitiveJacobian.isMonHom_of_point_mul
#print axioms PaperIIExternal.PrimitiveJacobian.clearedProjector
#print axioms PaperIIExternal.PrimitiveJacobian.clearedProjector_plus_old
#print axioms PaperIIExternal.PrimitiveJacobian.clearedProjector_isMonHom
#print axioms PaperIIExternal.PrimitiveJacobian.clearedProjector_norm_zero
#print axioms PaperIIExternal.PrimitiveJacobian.clearedProjector_on_kernel
#print axioms PaperIIExternal.PrimitiveJacobian.clearedProjector_square
#print axioms PaperIIExternal.PrimitiveJacobian.clearedProjector_abelian_image
#print axioms PaperIIExternal.PrimitiveJacobian.jacobian_cleared_primitive_abelian_image
#print axioms PaperIIExternal.PrimitiveJacobian.actual_dickson_cleared_primitive_image
