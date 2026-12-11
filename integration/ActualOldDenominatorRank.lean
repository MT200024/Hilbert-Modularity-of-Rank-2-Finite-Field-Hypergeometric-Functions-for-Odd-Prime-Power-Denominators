import PaperIIClean.ActualOldDenominatorOverBase
import ActualOldAffineDegree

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


set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 500000 in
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
  -- Work with the rank predicate of the exact affine ring morphism;
  -- no concrete comparison of function-field algebra terms is required.
  exact global_rank_of_spec_chart_rank sX sY
    (CommRingCat.ofHom (oldAffineRingMap L n k xi)) q i0 j0 hq hnc
    (actual_old_denominator_morphism_affine L n k g h xi hd he hs) (2*k+1)
    (actual_old_affine_scheme_finrank L n k g h xi hd he hs ht)

end
end PaperIIExternal.ActualRank
#print axioms PaperIIExternal.ActualRank.actual_old_denominator_rank
