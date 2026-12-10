import PaperIIClean.ActualOldDenominatorOverBase
import OldDenominatorDegreeBasis
import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Curves.SeparableClosedPoint
import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackPower

/-! Proposition #15: transport the verified actual affine degree to the
actual scheme morphism, then specialize the determinant norm. Neither
a prescribed rank nor a function-field comparison is assumed. -/
open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
namespace PaperIIExternal.ActualRank
noncomputable section
universe u

set_option maxHeartbeats 30000000 in
set_option backward.isDefEq.respectTransparency false in
theorem affine_function_field_degree {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] (f : R →+* S) (hf : Function.Injective f)
    [IsDominant (Spec.map (CommRingCat.ofHom f))] :
    letI : Algebra R S := f.toAlgebra
    letI : Algebra (Spec (.of R)).functionField (Spec (.of S)).functionField :=
      (dominantFunctionFieldMap (Spec.map (CommRingCat.ofHom f))).toAlgebra
    Module.finrank (Spec (.of R)).functionField (Spec (.of S)).functionField =
      Module.finrank R S := by
  let a : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom f)
  letI : Algebra R S := f.toAlgebra
  letI : Algebra (Spec (.of R)).functionField (Spec (.of S)).functionField :=
    (dominantFunctionFieldMap a).toAlgebra
  letI : Algebra R (Spec (.of S)).functionField :=
    ((algebraMap S (Spec (.of S)).functionField).comp f).toAlgebra
  letI : IsScalarTower R S (Spec (.of S)).functionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hη : a.base (genericPoint (Spec (.of S))) = genericPoint (Spec (.of R)) :=
    ((tfae_isDominant_of_isIntegral a).out 1 2).mp (inferInstance : IsDominant a)
  letI : IsScalarTower R (Spec (.of R)).functionField (Spec (.of S)).functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap S (Spec (.of S)).functionField (f x) =
      dominantFunctionFieldMap a (algebraMap R (Spec (.of R)).functionField x)
    -- The actual affine generic-stalk map is natural on coefficient rings.
    have hh := AlgebraicGeometry.stalkMap_toStalk_apply
      (CommRingCat.ofHom f) (genericPoint (Spec (.of S))) x
    dsimp [dominantFunctionFieldMap]
    simp only [RingHom.algebraMap_toAlgebra]
    -- The stalk transport along hη is the ordinary germ transport.
    simpa [a, Scheme.functionField, hη, ← ConcreteCategory.comp_apply] using hh.symm
  exact IsFractionRing.finrank_eq R (Spec (.of R)).functionField S
    (Spec (.of S)).functionField

variable (L : Type u) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
variable (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
variable (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)
local notation "A" => affineCoordinateRing L n xi
local notation "B" => affineCoordinateRing L (n*(2*k+1)) xi
local notation "Xn" => gluedQuotientCurve L (n*(2*k+1)) g xi hd
local notation "Yn" => gluedQuotientCurve L n h xi he
local notation "sX" => gluedCurveStructure L (n*(2*k+1)) g xi hd
local notation "sY" => gluedCurveStructure L n h xi he
local notation "i0" => curveAffineChartInclusion L (n*(2*k+1)) g xi hd
local notation "j0" => curveAffineChartInclusion L n h xi he
local notation "q" => actualOldDenominatorMorphism L n k g h xi hd he hs
local notation "a" => oldAffineCurveMap L n k xi

set_option maxHeartbeats 60000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem actual_old_denominator_rank :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank q (2*k+1) := by
  letI : IsDomain A := (glued_curve_integral_charts L n h xi he ht).1
  letI : IsDomain B := (glued_curve_integral_charts L (n*(2*k+1)) g xi hd hs).1
  letI : IsIntegral Xn := glued_curve_integral L (n*(2*k+1)) g xi hd hs
  letI : IsIntegral Yn := glued_curve_integral L n h xi he ht
  letI : IsProper sX := glued_curve_absolute_proper L (n*(2*k+1)) g xi hd
  letI : IsProper sY := glued_curve_absolute_proper L n h xi he
  letI : Smooth sY := glued_curve_smooth L n h xi he ht
  letI : IsVariety L sX := {}
  letI : IsVariety L sY := {}
  letI : IsCurve L sX := { topologicalKrullDim_eq_one :=
    actual_old_denominator_source_dimension L n k g xi hd hs }
  letI : IsCurve L sY := { topologicalKrullDim_eq_one :=
    actual_dickson_curve_dimension_for_old_map L xi n h he ht }
  letI : IsNormal Yn := isNormal_of_smooth_over_field sY
  have hq := actual_old_denominator_over_base L n k g h xi hd he hs
  have hnc : ¬ ∃ y : Yn, ∀ x : Xn, q.base x = y := by
    rintro ⟨y,hy⟩
    obtain ⟨b,c,hbc⟩ := actual_old_denominator_nonconstant L n k g h xi hd he hs
    exact hbc ((hy b).trans (hy c).symm)
  letI : LocallyOfFiniteType q := locallyOfFiniteType_of_isCurve_comp L sX sY q hq
  letI : IsDominant q := isDominant_of_not_constant L sX sY q hnc
  letI : IsDominant i0 := ⟨i0.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  letI : IsDominant j0 := ⟨j0.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
  letI : FaithfulSMul A B := OldDegree.actual_old_affine_faithful L n k xi
  have hinj : Function.Injective (oldAffineRingMap L n k xi) :=
    FaithfulSMul.algebraMap_injective A B
  letI : IsDominant a := by
    apply ((tfae_isDominant_of_isIntegral a).out 1 2).mpr
    rw [genericPoint_eq_bot_of_affine,genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap (oldAffineRingMap L n k xi) ⊥ = ⊥
    ext x
    simp [Ideal.mem_bot, map_eq_zero_iff _ hinj]
  let eX := Stacks.Chow.functionFieldEquiv_openImmersion i0
  let eY := Stacks.Chow.functionFieldEquiv_openImmersion j0
  letI : Algebra Yn.functionField Xn.functionField := (dominantFunctionFieldMap q).toAlgebra
  letI : Algebra (Spec (.of A)).functionField (Spec (.of B)).functionField :=
    (dominantFunctionFieldMap a).toAlgebra
  have hsq : (dominantFunctionFieldMap a).comp eY.toRingHom =
      eX.toRingHom.comp (dominantFunctionFieldMap q) := by
    change (dominantFunctionFieldMap a).comp (dominantFunctionFieldMap j0) =
      (dominantFunctionFieldMap i0).comp (dominantFunctionFieldMap q)
    rw [← Stacks.Chow.dominantFunctionFieldMap_comp,
      ← Stacks.Chow.dominantFunctionFieldMap_comp,
      actual_old_denominator_morphism_affine L n k g h xi hd he hs]
  have hcomp := Algebra.finrank_eq_of_equiv_equiv eY eX hsq
  have ha : Module.finrank (Spec (.of A)).functionField (Spec (.of B)).functionField =
      2*k+1 := (affine_function_field_degree (oldAffineRingMap L n k xi) hinj).trans
      (OldDegree.actual_old_affine_rank L n k xi)
  have hdegree : degreeOver q = 2*k+1 := by
    rw [degreeOver_eq_finrank q (by rfl)]
    exact hcomp.trans ha
  have hrank := isFiniteLocallyFreeOfRank_degreeOver_of_not_constant sX sY q hq hnc
  change Stacks.Morphisms.IsFiniteLocallyFreeOfRank q (degreeOver q) at hrank
  rw [hdegree] at hrank
  exact hrank

/-- Absolute norm on the actual Dickson model, with no rank hypothesis. -/
def actual_old_picard_norm :
    Scheme.picardGroup Xn →+ Scheme.picardGroup Yn := by
  letI := actual_old_denominator_isFinite L n k g h xi hd he hs
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact (Stacks.Divisors.normPicardData q (2*k+1)
    (Stacks.Norm.finiteLocallyFreeNormOfRank q (2*k+1) (by omega)).val).picardMap

theorem actual_old_picard_norm_pullback :
    Stacks.Divisors.HasNormPullbackPower q (2*k+1)
      (actual_old_picard_norm L n k g h xi hd he hs ht) := by
  letI := actual_old_denominator_isFinite L n k g h xi hd he hs
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact Stacks.Divisors.hasNormPullbackPower_normPicardData q (2*k+1)
    (Stacks.Norm.finiteLocallyFreeNormOfRank q (2*k+1) (by omega)).val

end
end PaperIIExternal.ActualRank
#print axioms PaperIIExternal.ActualRank.affine_function_field_degree
#print axioms PaperIIExternal.ActualRank.actual_old_denominator_rank
#print axioms PaperIIExternal.ActualRank.actual_old_picard_norm
#print axioms PaperIIExternal.ActualRank.actual_old_picard_norm_pullback
