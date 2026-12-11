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


/-! The concrete wrappers use explicitly supplied domains and ring rank.
The generic proof is compiled separately; no search through the full
glued geometry is needed for the affine function-field identification. -/

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_old_affine_dominant : IsDominant a := by
  let hA : IsDomain A := (glued_curve_integral_charts L n h xi he ht).1
  let hB : IsDomain B := (glued_curve_integral_charts L (n*(2*k+1)) g xi hd hs).1
  change IsDominant (Spec.map (CommRingCat.ofHom (oldAffineRingMap L n k xi)))
  exact @spec_map_dominant_of_positive_rank (CommRingCat.of A) (CommRingCat.of B)
    hA hB (CommRingCat.ofHom (oldAffineRingMap L n k xi)) (2*k+1) (by omega)
    (@OldDegree.actual_old_affine_rank L _ _ n k xi hA hB)

#print axioms PaperIIExternal.ActualRank.actual_old_affine_dominant

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_old_affine_scheme_finrank :
    letI : IsDomain A := (glued_curve_integral_charts L n h xi he ht).1
    letI : IsDomain B := (glued_curve_integral_charts L (n*(2*k+1)) g xi hd hs).1
    AffineFunctionFieldRank (CommRingCat.ofHom (oldAffineRingMap L n k xi)) (2*k+1) := by
  let hA : IsDomain A := (glued_curve_integral_charts L n h xi he ht).1
  let hB : IsDomain B := (glued_curve_integral_charts L (n*(2*k+1)) g xi hd hs).1
  -- The exact same bundled rings and map occur on both sides.
  -- Keep the function-field rank predicate opaque here; unfold it
  -- only in the generic transport theorem on abstract schemes.
  exact @spec_map_has_function_field_rank (CommRingCat.of A) (CommRingCat.of B)
    hA hB (CommRingCat.ofHom (oldAffineRingMap L n k xi)) (2*k+1) (by omega)
    (@OldDegree.actual_old_affine_rank L _ _ n k xi hA hB)

#print axioms PaperIIExternal.ActualRank.actual_old_affine_scheme_finrank

end
end PaperIIExternal.ActualRank
