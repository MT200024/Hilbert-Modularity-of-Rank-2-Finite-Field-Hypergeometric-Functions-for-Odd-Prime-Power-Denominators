import PaperIIClean.CompletedCuspParity

/-! The actual old-denominator map of the manuscript is a morphism over
the coefficient field, not merely an underlying map of schemes.
This does not assert that it is finite flat of the prescribed rank. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
variable (L : Type u) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
variable (hs : (Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
local notation "Xn" => gluedQuotientCurve L (n*(2*k+1)) g xi hd
local notation "sX" => gluedCurveStructure L (n*(2*k+1)) g xi hd
local notation "sY" => gluedCurveStructure L n h xi he
local notation "i0" => curveAffineChartInclusion L (n*(2*k+1)) g xi hd
local notation "j0" => curveAffineChartInclusion L n h xi he
local notation "qold" => actualOldDenominatorMorphism L n k g h xi hd he hs

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
theorem actual_old_denominator_over_base : qold ≫ sY = sX := by
  letI : IsIntegral Xn := glued_curve_integral L (n*(2*k+1)) g xi hd hs
  letI : IsDominant i0 := by
    constructor
    have hh := actual_old_affine_chart_dense L n k g xi hd hs
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.coe_opensRange] at hh
    exact hh
  apply ext_of_isDominant_of_isSeparated (terminal.from (Spec (CommRingCat.of L)))
    (by simp) i0
  have hx : i0 ≫ sX = affineCoverMap L (n*(2*k+1)) xi ≫ baseAffineStructure L :=
    glued_curve_structure_left L (n*(2*k+1)) g xi hd
  have hy : j0 ≫ sY = affineCoverMap L n xi ≫ baseAffineStructure L :=
    glued_curve_structure_left L n h xi he
  rw [← Category.assoc, actual_old_denominator_morphism_affine,
    Category.assoc, hy, old_affine_map_over_field, ← hx]

/-- The old-denominator map in the category on which the relative Picard
functors and their base changes are defined. -/
def actualOldDenominatorOver :
    Over.mk sX ⟶ Over.mk sY :=
  Over.homMk qold (actual_old_denominator_over_base L n k g h xi hd he hs)

/-- The actual old-denominator morphism is proper: both models are proper
over the base field, and the already established base identity identifies
the composite. No finiteness or rank hypothesis is introduced. -/
theorem actual_old_denominator_isProper : IsProper qold := by
  letI : IsProper sY := glued_curve_absolute_proper L n h xi he
  letI : IsProper (qold ≫ sY) := by
    rw [actual_old_denominator_over_base L n k g h xi hd he hs]
    exact glued_curve_absolute_proper L (n*(2*k+1)) g xi hd
  exact IsProper.of_comp qold sY

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_over_base
#print axioms PaperIIClean.Manuscript.ToricGeometry.actualOldDenominatorOver

#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_isProper
