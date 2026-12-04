import PaperIIClean.CompletedCuspParity
import PaperIIClean.EulerQuotientGeometry

/-! Paper I PlusCurveJacobian: pointed universal property for the actual
Dickson curve. Existence/representability is a separate literature input;
this file proves induced morphisms once the actual pointed Jacobians exist. -/
namespace PaperIIClean.Manuscript.PaperIReuse
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open ToricGeometry
noncomputable section
universe u
variable (K : Type u) [Field K]
local notation "S" => Spec (CommRingCat.of K)
local notation "O" => Over S
local notation "pt" => Over.mk (𝟙 S)

structure PointedJacobianData (C : O) (b : pt ⟶ C) (J : CommGrp O) where
  proper : IsProper J.X.hom
  smooth : Smooth J.X.hom
  connected : GeometricallyConnected J.X.hom
  aj : C ⟶ J.X
  at_origin : b ≫ aj = (1 : pt ⟶ J.X)
  factors : ∀ (A : CommGrp O), IsProper A.X.hom → Smooth A.X.hom →
    GeometricallyConnected A.X.hom → ∀ f : C ⟶ A.X,
    b ≫ f = (1 : pt ⟶ A.X) →
    ∃! g : J ⟶ A, aj ≫ g.hom.hom.hom = f

variable [CharZero K]

def dicksonOver (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch K N xi).natDegree = 2*g+2) : O :=
  Over.mk (gluedCurveStructure K N g xi hd)

def dicksonOrigin (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch K N xi).natDegree = 2*g+2) :
    pt ⟶ dicksonOver K N g xi hd :=
  Over.homMk (curveBranchBasePoint K N g xi hd)
    (curve_branch_base_point_section K N g xi hd)

variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch K (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (Module42.manuscriptBranch K n xi).natDegree = 2*h+2)
local notation "Xn" => gluedQuotientCurve K (n*(2*k+1)) g xi hd
local notation "Yn" => gluedQuotientCurve K n h xi he
local notation "i0" => curveAffineChartInclusion K (n*(2*k+1)) g xi hd
local notation "j0" => curveAffineChartInclusion K n h xi he
local notation "sX" => gluedCurveStructure K (n*(2*k+1)) g xi hd
local notation "sY" => gluedCurveStructure K n h xi he

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
theorem old_denominator_over_base
    (hs : (Module42.manuscriptBranch K (n*(2*k+1)) xi).Separable) :
    actualOldDenominatorMorphism K n k g h xi hd he hs ≫ sY = sX := by
  letI : IsIntegral Xn := glued_curve_integral K (n*(2*k+1)) g xi hd hs
  letI : IsDominant i0 := ⟨by
    have hh := actual_old_affine_chart_dense K n k g xi hd hs
    simpa [DenseRange, Scheme.Hom.image_top_eq_opensRange] using hh⟩
  apply AlgebraicGeometry.ext_of_isDominant_of_isSeparated
    (terminal.from (Spec (CommRingCat.of K))) (terminal.hom_ext _ _) i0
  calc
    i0 ≫ (actualOldDenominatorMorphism K n k g h xi hd he hs ≫ sY) =
        (i0 ≫ actualOldDenominatorMorphism K n k g h xi hd he hs) ≫ sY :=
      (Category.assoc _ _ _).symm
    _ = (oldAffineCurveMap K n k xi ≫ j0) ≫ sY := by
      rw [actual_old_denominator_morphism_affine]
    _ = oldAffineCurveMap K n k xi ≫
        (affineCoverMap K n xi ≫ baseAffineStructure K) := by
      have hchart : j0 ≫ sY = affineCoverMap K n xi ≫ baseAffineStructure K :=
        glued_curve_structure_left K n h xi he
      rw [Category.assoc, hchart]
    _ = affineCoverMap K (n*(2*k+1)) xi ≫ baseAffineStructure K :=
      old_affine_map_over_field K xi n k
    _ = i0 ≫ sX := (glued_curve_structure_left K (n*(2*k+1)) g xi hd).symm

def oldDenominatorOver
    (hs : (Module42.manuscriptBranch K (n*(2*k+1)) xi).Separable) :
    dicksonOver K (n*(2*k+1)) g xi hd ⟶ dicksonOver K n h xi he :=
  Over.homMk (actualOldDenominatorMorphism K n k g h xi hd he hs)
    (old_denominator_over_base K n k g h xi hd he hs)

theorem old_denominator_over_pointed
    (hs : (Module42.manuscriptBranch K (n*(2*k+1)) xi).Separable) :
    dicksonOrigin K (n*(2*k+1)) g xi hd ≫ oldDenominatorOver K n k g h xi hd he hs =
      dicksonOrigin K n h xi he := by
  apply (Over.forget (Spec (CommRingCat.of K))).map_injective
  change curveBranchBasePoint K (n*(2*k+1)) g xi hd ≫
    actualOldDenominatorMorphism K n k g h xi hd he hs =
    curveBranchBasePoint K n h xi he
  exact actual_old_denominator_morphism_pointed K n k g h xi hd he hs

/-- The universal property supplies the map on actual Jacobians associated
to the verified old-denominator morphism, rather than an abstract norm map.
Its identification with the Picard norm still needs the Jacobian comparison. -/
theorem old_denominator_jacobian_map
    (hs : (Module42.manuscriptBranch K (n*(2*k+1)) xi).Separable)
    (J A : CommGrp O)
    (j : PointedJacobianData K (dicksonOver K (n*(2*k+1)) g xi hd)
      (dicksonOrigin K (n*(2*k+1)) g xi hd) J)
    (a : PointedJacobianData K (dicksonOver K n h xi he)
      (dicksonOrigin K n h xi he) A) :
    ∃! f : J ⟶ A, j.aj ≫ f.hom.hom.hom =
      oldDenominatorOver K n k g h xi hd he hs ≫ a.aj := by
  apply j.factors A a.proper a.smooth a.connected
  rw [← Category.assoc,old_denominator_over_pointed,a.at_origin]

end
end PaperIIClean.Manuscript.PaperIReuse
#print axioms PaperIIClean.Manuscript.PaperIReuse.old_denominator_over_base
#print axioms PaperIIClean.Manuscript.PaperIReuse.old_denominator_jacobian_map
