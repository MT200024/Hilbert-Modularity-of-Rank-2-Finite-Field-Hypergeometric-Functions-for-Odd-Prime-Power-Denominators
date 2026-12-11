import PaperIIClean.ActualOldDenominatorOverBase
import OldDenominatorDegreeBasis
import AffineFunctionFieldDegree

/-! Proposition #15: exact rank for the actual glued Dickson curves.
Use small generic lemmas proved in the separate field comparison module. -/
open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
namespace PaperIIExternal.ActualRank
noncomputable section
universe u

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

include hd he hs ht


set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Explicit injectivity and dominance of the actual affine chart map. -/
theorem actual_old_affine_dominant : IsDominant a := by
  letI : IsDomain A := (glued_curve_integral_charts L n h xi he ht).1
  letI : IsDomain B := (glued_curve_integral_charts L (n*(2*k+1)) g xi hd hs).1
  letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
  letI : Module A B := Algebra.toModule
  letI : SMul A B := (inferInstance : Module A B).toSMul
  letI : FaithfulSMul A B := OldDegree.actual_old_affine_faithful L n k xi
  have hinj : Function.Injective (oldAffineRingMap L n k xi) :=
    FaithfulSMul.algebraMap_injective A B
  apply ((tfae_isDominant_of_isIntegral a).out 1 2).mpr
  rw [genericPoint_eq_bot_of_affine,genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  change Ideal.comap (oldAffineRingMap L n k xi) ⊥ = ⊥
  apply Ideal.ext
  intro x
  change oldAffineRingMap L n k xi x ∈ (⊥ : Ideal B) ↔ x ∈ (⊥ : Ideal A)
  simp only [Ideal.mem_bot]
  constructor
  · intro hx
    apply hinj
    rw [hx,map_zero]
  · intro hx
    rw [hx,map_zero]

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Specialize the generic affine function-field rank comparison.
Explicitly choose the coordinate ring algebra and dominance; keep this
calculation separate from all global curve typeclass searches. -/
theorem actual_old_affine_scheme_finrank :
    letI : IsDomain A := (glued_curve_integral_charts L n h xi he ht).1
    letI : IsDomain B := (glued_curve_integral_charts L (n*(2*k+1)) g xi hd hs).1
    letI : IsDominant a := actual_old_affine_dominant L n k g h xi hd he hs ht
    letI : Algebra (Spec (.of A)).functionField (Spec (.of B)).functionField :=
      (dominantFunctionFieldMap a).toAlgebra
    Module.finrank (Spec (.of A)).functionField (Spec (.of B)).functionField = 2*k+1 := by
  letI : IsDomain A := (glued_curve_integral_charts L n h xi he ht).1
  letI : IsDomain B := (glued_curve_integral_charts L (n*(2*k+1)) g xi hd hs).1
  letI haDom : IsDominant a := actual_old_affine_dominant L n k g h xi hd he hs ht
  letI : Algebra (Spec (.of A)).functionField (Spec (.of B)).functionField :=
    (dominantFunctionFieldMap a).toAlgebra
  letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
  letI : Module A B := Algebra.toModule
  letI : SMul A B := (inferInstance : Module A B).toSMul
  letI : FaithfulSMul A B := OldDegree.actual_old_affine_faithful L n k xi
  have hinj : Function.Injective (oldAffineRingMap L n k xi) :=
    FaithfulSMul.algebraMap_injective A B
  have ha0 := @affine_function_field_degree (CommRingCat.of A) (CommRingCat.of B)
    (inferInstance : IsDomain A) (inferInstance : IsDomain B)
    (CommRingCat.ofHom (oldAffineRingMap L n k xi)) hinj
    (by change IsDominant a; exact haDom)
  -- State the intermediate equality before transitivity to keep
  -- coercion and typeclass unification out of the global proof.
  have hr : Module.finrank A B = 2*k+1 := OldDegree.actual_old_affine_rank L n k xi
  change Module.finrank (Spec (.of A)).functionField (Spec (.of B)).functionField =
    Module.finrank A B at ha0
  exact ha0.trans hr

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxHeartbeats 500000 in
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
  have hnc : ¬ ∃ y : Yn, ∀ x : Xn, (q).base x = y := by
    rintro ⟨y,hy⟩
    obtain ⟨b,c,hbc⟩ := actual_old_denominator_nonconstant L n k g h xi hd he hs
    exact hbc ((hy b).trans (hy c).symm)
  letI : IsDominant i0 := ⟨(i0).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  letI : IsDominant j0 := ⟨(j0).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  letI : IsDominant a := actual_old_affine_dominant L n k g h xi hd he hs ht
  exact global_rank_of_chart_finrank sX sY a q i0 j0 hq hnc
    (actual_old_denominator_morphism_affine L n k g h xi hd he hs) (2*k+1)
    (actual_old_affine_scheme_finrank L n k g h xi hd he hs ht)

end
end PaperIIExternal.ActualRank
#print axioms PaperIIExternal.ActualRank.actual_old_affine_dominant
#print axioms PaperIIExternal.ActualRank.actual_old_affine_scheme_finrank
#print axioms PaperIIExternal.ActualRank.actual_old_denominator_rank
