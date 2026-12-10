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

/-- Proof-irrelevant transport of the actual function-field map along
an equality of dominant morphisms. -/
private theorem dominant_map_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f g : X ⟶ Y) [IsDominant f] [IsDominant g] (h : f = g) :
    dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
  subst g
  rfl

set_option maxHeartbeats 30000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affine_generic_germ_natural {R S : CommRingCat.{u}}
    [IsDomain R] [IsDomain S] (f : R ⟶ S) [IsDominant (Spec.map f)] (x : R) :
    dominantFunctionFieldMap (Spec.map f) (algebraMap R (Spec R).functionField x) =
      algebraMap S (Spec S).functionField (f x) := by
  letI : Nonempty (⊤ : (Spec R).Opens) := ⟨⟨genericPoint (Spec R), trivial⟩⟩
  letI : Nonempty (⊤ : (Spec S).Opens) := ⟨⟨genericPoint (Spec S), trivial⟩⟩
  have hn : (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) =
      (Scheme.ΓSpecIso S).inv (f x) := by
    simpa only [CommRingCat.comp_apply] using
      congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => m x)
        (Scheme.ΓSpecIso_inv_naturality f).symm
  change dominantFunctionFieldMap (Spec.map f)
    ((Spec R).germToFunctionField ⊤ ((Scheme.ΓSpecIso R).inv x)) =
      (Spec S).germToFunctionField ⊤ ((Scheme.ΓSpecIso S).inv (f x))
  rw [dominantFunctionFieldMap_germToFunctionField_of_mem (Spec.map f)
    (genericPoint (Spec S)) ⊤ trivial ⊤ trivial le_top]
  congr 1

set_option maxHeartbeats 40000000 in
set_option backward.isDefEq.respectTransparency false in
theorem affine_function_field_degree {R S : CommRingCat.{u}}
    [IsDomain R] [IsDomain S] (f : R ⟶ S) (hf : Function.Injective f.hom)
    [IsDominant (Spec.map f)] :
    letI : Algebra R S := f.hom.toAlgebra
    letI : Algebra (Spec R).functionField (Spec S).functionField :=
      (dominantFunctionFieldMap (Spec.map f)).toAlgebra
    Module.finrank (Spec R).functionField (Spec S).functionField =
      Module.finrank R S := by
  letI : Algebra R S := f.hom.toAlgebra
  letI : Algebra (Spec R).functionField (Spec S).functionField :=
    (dominantFunctionFieldMap (Spec.map f)).toAlgebra
  letI : Algebra R (Spec R).functionField := inferInstance
  letI : Algebra S (Spec S).functionField := inferInstance
  letI : IsFractionRing R (Spec R).functionField := functionField_isFractionRing_of_affine R
  letI : IsFractionRing S (Spec S).functionField := functionField_isFractionRing_of_affine S
  letI : Algebra R (Spec S).functionField :=
    ((algebraMap S (Spec S).functionField).comp f.hom).toAlgebra
  letI : IsScalarTower R S (Spec S).functionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower R (Spec R).functionField (Spec S).functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap S (Spec S).functionField (f x) =
      dominantFunctionFieldMap (Spec.map f) (algebraMap R (Spec R).functionField x)
    exact (affine_generic_germ_natural f x).symm
  exact IsFractionRing.finrank_eq R (Spec R).functionField S (Spec S).functionField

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

include hs ht

set_option maxHeartbeats 100000000 in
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
  have hnc : ¬ ∃ y : Yn, ∀ x : Xn, (q).base x = y := by
    rintro ⟨y,hy⟩
    obtain ⟨b,c,hbc⟩ := actual_old_denominator_nonconstant L n k g h xi hd he hs
    exact hbc ((hy b).trans (hy c).symm)
  letI : LocallyOfFiniteType q := locallyOfFiniteType_of_isCurve_comp L sX sY q hq
  letI : IsDominant q := isDominant_of_not_constant L sX sY q hnc
  letI : IsDominant i0 := ⟨(i0).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  letI : IsDominant j0 := ⟨(j0).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
  letI : Module A B := Algebra.toModule
  letI : SMul A B := (inferInstance : Module A B).toSMul
  letI : FaithfulSMul A B := OldDegree.actual_old_affine_faithful L n k xi
  have hinj : Function.Injective (oldAffineRingMap L n k xi) :=
    FaithfulSMul.algebraMap_injective A B
  letI haDom : IsDominant a := by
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
      rw [hx, map_zero]
    · intro hx
      rw [hx, map_zero]
  let eX := Stacks.Chow.functionFieldEquiv_openImmersion i0
  let eY := Stacks.Chow.functionFieldEquiv_openImmersion j0
  letI : Algebra (Yn).functionField (Xn).functionField := (dominantFunctionFieldMap q).toAlgebra
  letI : Algebra (Spec (.of A)).functionField (Spec (.of B)).functionField :=
    (dominantFunctionFieldMap a).toAlgebra
  have hsq : (dominantFunctionFieldMap a).comp eY.toRingHom =
      eX.toRingHom.comp (dominantFunctionFieldMap q) := by
    change (dominantFunctionFieldMap a).comp (dominantFunctionFieldMap j0) =
      (dominantFunctionFieldMap i0).comp (dominantFunctionFieldMap q)
    calc
      _ = dominantFunctionFieldMap (a ≫ j0) :=
        (Stacks.Chow.dominantFunctionFieldMap_comp a j0).symm
      _ = dominantFunctionFieldMap (i0 ≫ q) :=
        dominant_map_congr _ _ (actual_old_denominator_morphism_affine L n k g h xi hd he hs).symm
      _ = _ := Stacks.Chow.dominantFunctionFieldMap_comp i0 q
  have hcomp := Algebra.finrank_eq_of_equiv_equiv eY eX hsq
  -- The dominance proof above concerns exactly this Spec.map, but
  -- instance synthesis does not unfold oldAffineCurveMap to find it.
  -- Pass the already proved dominance explicitly, not as a new hypothesis.
  have ha0 := @affine_function_field_degree (CommRingCat.of A) (CommRingCat.of B)
    (inferInstance : IsDomain A) (inferInstance : IsDomain B)
    (CommRingCat.ofHom (oldAffineRingMap L n k xi)) hinj
    (by
      change IsDominant a
      exact haDom)
  have ha : Module.finrank (Spec (.of A)).functionField (Spec (.of B)).functionField =
      2*k+1 := ha0.trans (OldDegree.actual_old_affine_rank L n k xi)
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
