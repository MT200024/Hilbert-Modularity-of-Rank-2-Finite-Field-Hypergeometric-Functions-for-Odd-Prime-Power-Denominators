import PaperIIClean.CompletedCuspParity
import StacksFrontier.AlgebraicGeometry.Curves.FlatMorphism
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
import StacksFrontier.AlgebraicGeometry.CurveFiniteMorphism.Basic
import StacksFrontier.AlgebraicGeometry.Duality.Lichtenbaum.VarietyTopCohomology
import StacksFrontier.RingTheory.NoetherNormalization.Basic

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

set_option maxHeartbeats 60000000 in
set_option synthInstance.maxHeartbeats 1000000 in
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

/-- The odd Dickson polynomial distinguishes the two rational values
2 and -2. This is a polynomial identity over the actual coefficient field. -/
theorem old_dickson_at_neg_two (k : ℕ) :
    (Module26.D L (2*k+1)).eval (-2 : L) = -2 := by
  have hh := Module26.D_eval (-1 : L) (by norm_num) (2*k+1)
  norm_num [pow_add, pow_mul] at hh ⊢ <;> exact hh

/- The image of the affine coordinate Z-2 is nonzero in the source ring,
by injectivity of the monic quadratic algebra's coefficient embedding. -/
set_option maxHeartbeats 60000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem old_affine_coordinate_difference_ne_zero :
    oldAffineRingMap L n k xi (affineBaseCoordinate L n xi - 2) ≠ 0 := by
  have hpos : 0 < (branchEquation L (n*(2*k+1)) xi).natDegree := by
    rw [branchEquation_degree]; decide
  have hdegree : 0 < (branchEquation L (n*(2*k+1)) xi).degree := by
    rw [Polynomial.degree_eq_natDegree (branchEquation_monic L (n*(2*k+1)) xi).ne_zero]
    exact_mod_cast hpos
  have hinj : Function.Injective
      (algebraMap (Polynomial L) (affineCoordinateRing L (n*(2*k+1)) xi)) := by
    simpa only [AdjoinRoot.algebraMap_eq] using
      (AdjoinRoot.of.injective_of_monic_of_degree_pos
        (branchEquation_monic L (n*(2*k+1)) xi) hdegree)
  rw [map_sub, (old_affine_ring_map_coordinates L n k xi).1, map_ofNat]
  apply sub_ne_zero.mpr
  intro hh
  have hp : Module26.D L (2*k+1) = (2 : Polynomial L) :=
    hinj (hh.trans (by simp only [map_ofNat]))
  have hv := congrArg (Polynomial.eval (-2 : L)) hp
  rw [old_dickson_at_neg_two L k] at hv
  norm_num at hv

/- Separate the elementary ring-homomorphism calculation from the geometric
proof, so backward elaboration's relaxed transparency does not trigger
unrelated scalar-action typeclass searches. -/
set_option maxHeartbeats 8000000 in
private theorem branch_base_point_coordinate_difference_zero :
    branchBasePointRingMap L n xi (affineBaseCoordinate L n xi - 2) = 0 := by
  let f : affineCoordinateRing L n xi →+* L := branchBasePointRingMap L n xi
  have hcoord : f (affineBaseCoordinate L n xi) = (2 : L) :=
    (branch_base_point_coordinates L n xi).1
  have htwo : f (2 : affineCoordinateRing L n xi) = (2 : L) := by
    calc
      f (2 : affineCoordinateRing L n xi) = f (1 + 1) := by
        rw [one_add_one_eq_two]
      _ = f 1 + f 1 := map_add f 1 1
      _ = 2 := by rw [map_one, one_add_one_eq_two]
  change f (affineBaseCoordinate L n xi - 2) = 0
  calc
    f (affineBaseCoordinate L n xi - 2) =
        f (affineBaseCoordinate L n xi) - f 2 := map_sub f _ _
    _ = 0 := by rw [hcoord, htwo, sub_self]

/- Two actual points of the source curve have distinct images: the
generic affine prime and the rational branch prime. No nonconstancy
assumption is included. -/
set_option maxHeartbeats 60000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem actual_old_denominator_nonconstant :
    ∃ a b : Xn, (qold).base a ≠ (qold).base b := by
  let R := affineCoordinateRing L (n*(2*k+1)) xi
  letI : IsDomain R := (glued_curve_integral_charts L (n*(2*k+1)) g xi hd hs).1
  let a : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  let b : PrimeSpectrum R :=
    PrimeSpectrum.comap (branchBasePointRingMap L (n*(2*k+1)) xi)
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L)
  let z : affineCoordinateRing L n xi := affineBaseCoordinate L n xi - 2
  have hz : z ∈ (PrimeSpectrum.comap (oldAffineRingMap L n k xi) b).asIdeal := by
    change branchBasePointRingMap L (n*(2*k+1)) xi (oldAffineRingMap L n k xi z)
      ∈ (⊥ : Ideal L)
    rw [← RingHom.comp_apply, old_affine_point_ring_compatibility]
    rw [Ideal.mem_bot]
    exact branch_base_point_coordinate_difference_zero L n xi
  have hneq : PrimeSpectrum.comap (oldAffineRingMap L n k xi) a ≠
      PrimeSpectrum.comap (oldAffineRingMap L n k xi) b := by
    intro heq
    rw [← heq] at hz
    change oldAffineRingMap L n k xi z ∈ (⊥ : Ideal R) at hz
    exact old_affine_coordinate_difference_ne_zero L n k xi (Ideal.mem_bot.mp hz)
  refine ⟨(i0).base a, (i0).base b, ?_⟩
  intro hab
  have hh : (i0 ≫ qold).base a = (i0 ≫ qold).base b := hab
  rw [actual_old_denominator_morphism_affine L n k g h xi hd he hs] at hh
  have hj : (j0).base ((oldAffineCurveMap L n k xi).base a) =
      (j0).base ((oldAffineCurveMap L n k xi).base b) := hh
  exact hneq ((j0).isOpenEmbedding.injective hj)

/- Dimension of the actual source curve, via its integral affine chart.
This repeats the small dimension argument independently of the heavy
Jacobian library. -/
set_option maxHeartbeats 60000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem actual_dickson_curve_dimension_for_old_map (M j : ℕ)
    (hdM : (Module42.manuscriptBranch L M xi).natDegree = 2*j+2)
    (hsM : (Module42.manuscriptBranch L M xi).Separable) :
    topologicalKrullDim (gluedQuotientCurve L M j xi hdM) = 1 := by
  letI : IsIntegral (gluedQuotientCurve L M j xi hdM) := glued_curve_integral L M j xi hdM hsM
  letI : IsProper (gluedCurveStructure L M j xi hdM) := glued_curve_absolute_proper L M j xi hdM
  letI : IsDomain (affineCoordinateRing L M xi) :=
    (glued_curve_integral_charts L M j xi hdM hsM).1
  letI : Module.Finite (Polynomial L) (affineCoordinateRing L M xi) :=
    affine_double_cover_finite M xi
  letI : Algebra.IsIntegral (Polynomial L) (affineCoordinateRing L M xi) :=
    Algebra.IsIntegral.of_finite _ _
  have hpos : 0 < (branchEquation L M xi).natDegree := by
    rw [branchEquation_degree]; decide
  have hdegree : 0 < (branchEquation L M xi).degree := by
    rw [Polynomial.degree_eq_natDegree (branchEquation_monic L M xi).ne_zero]
    exact_mod_cast hpos
  have hinj : Function.Injective
      (algebraMap (Polynomial L) (affineCoordinateRing L M xi)) := by
    simpa only [AdjoinRoot.algebraMap_eq] using
      (AdjoinRoot.of.injective_of_monic_of_degree_pos
        (branchEquation_monic L M xi) hdegree)
  have hdim := ringKrullDim_eq_of_injective_isIntegral
    (algebraMap (Polynomial L) (affineCoordinateRing L M xi)) hinj
    (algebraMap_isIntegral_iff.mpr inferInstance)
  refine (Stacks.Duality.Lichtenbaum.topologicalKrullDim_eq_of_isOpenImmersion L (curveAffineChartInclusion L M j xi hdM) (gluedCurveStructure L M j xi hdM)).trans ?_
  change topologicalKrullDim (PrimeSpectrum (affineCoordinateRing L M xi)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← hdim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

include hs in
theorem actual_old_denominator_source_dimension :
    topologicalKrullDim Xn = 1 :=
  actual_dickson_curve_dimension_for_old_map L xi (n*(2*k+1)) g hd hs

/- Finiteness of the actual global old-denominator map, not a conditional
norm construction. The generic degree and flatness are separate goals. -/
set_option maxHeartbeats 60000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem actual_old_denominator_isFinite : IsFinite qold := by
  letI : IsIntegral Xn := glued_curve_integral L (n*(2*k+1)) g xi hd hs
  letI : IsProper sX := glued_curve_absolute_proper L (n*(2*k+1)) g xi hd
  letI : IsProper qold := actual_old_denominator_isProper L n k g h xi hd he hs
  letI : IsLocallyNoetherian Xn := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : CompactSpace Xn := QuasiCompact.compactSpace_of_compactSpace sX
  letI : IsNoetherian Xn := ⟨⟩
  exact AlgebraicGeometry.isFinite_of_isProper_of_exists_apply_ne qold
    (le_of_eq (actual_old_denominator_source_dimension L n k g xi hd hs))
    (actual_old_denominator_nonconstant L n k g h xi hd he hs)

/- Flatness of the specified old-denominator map between the two
separable Dickson models. Target separability is explicit, not an
assumption of flatness or of the desired rank. -/
set_option maxHeartbeats 60000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem actual_old_denominator_isFlat
    (hsY : (Module42.manuscriptBranch L n xi).Separable) :
    Flat qold := by
  letI : IsIntegral Xn := glued_curve_integral L (n*(2*k+1)) g xi hd hs
  letI : IsIntegral (gluedQuotientCurve L n h xi he) :=
    glued_curve_integral L n h xi he hsY
  letI : IsProper sX := glued_curve_absolute_proper L (n*(2*k+1)) g xi hd
  letI : IsProper sY := glued_curve_absolute_proper L n h xi he
  letI : Smooth sY := glued_curve_smooth L n h xi he hsY
  letI : IsVariety L sX := {}
  letI : IsVariety L sY := {}
  letI : IsCurve L sX := { topologicalKrullDim_eq_one :=
    actual_old_denominator_source_dimension L n k g xi hd hs }
  have hdimY : topologicalKrullDim (gluedQuotientCurve L n h xi he) = 1 :=
    actual_dickson_curve_dimension_for_old_map L xi n h he hsY
  letI : IsCurve L sY := { topologicalKrullDim_eq_one := hdimY }
  letI : IsNormal (gluedQuotientCurve L n h xi he) :=
    isNormal_of_smooth_over_field sY
  obtain ⟨a,b,hab⟩ := actual_old_denominator_nonconstant L n k g h xi hd he hs
  have hrange : (Set.range qold).Nontrivial :=
    ⟨(qold).base a, ⟨a,rfl⟩, (qold).base b, ⟨b,rfl⟩, hab⟩
  exact (Flat.iff_flat_stalkMap qold).2
    (isFlat_of_nonconstant_of_isNormal sX sY qold
      (actual_old_denominator_over_base L n k g h xi hd he hs) hrange)

/- Finite local freeness, without yet asserting its constant rank. -/
set_option maxHeartbeats 60000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem actual_old_denominator_isFiniteLocallyFree
    (hsY : (Module42.manuscriptBranch L n xi).Separable) :
    Stacks.Morphisms.IsFiniteLocallyFree qold := by
  letI : IsProper sY := glued_curve_absolute_proper L n h xi he
  letI : IsLocallyNoetherian (gluedQuotientCurve L n h xi he) :=
    LocallyOfFiniteType.isLocallyNoetherian sY
  exact (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_of_isLocallyNoetherian qold).2
    ⟨actual_old_denominator_isFinite L n k g h xi hd he hs,
      actual_old_denominator_isFlat L n k g h xi hd he hs hsY⟩

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_over_base
#print axioms PaperIIClean.Manuscript.ToricGeometry.actualOldDenominatorOver

#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_isProper

#print axioms PaperIIClean.Manuscript.ToricGeometry.old_dickson_at_neg_two
#print axioms PaperIIClean.Manuscript.ToricGeometry.old_affine_coordinate_difference_ne_zero
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_nonconstant
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_dickson_curve_dimension_for_old_map
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_source_dimension
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_isFinite

#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_isFlat
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_isFiniteLocallyFree
