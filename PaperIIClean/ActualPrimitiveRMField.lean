import PaperIIClean.ActualTorusDescent
import PaperIIClean.PrimitiveRMAssembly

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open Polynomial IntermediateField
open scoped TensorProduct

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
noncomputable section
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 200000

section Generator
variable {F L A : Type*} [Field F] [Field L] [Algebra F L]
  [Ring A] [Nontrivial A] [Algebra F A]

/-- No extra generation premise: each element of the actual simple
extension is a polynomial in the scalar generator, by the quotient
construction already verified in ActualRMIdentification. -/
theorem rmActionFromGenerator_polynomial (s : L) (T : A)
    (hs : IsIntegral F s) (h : Polynomial.aeval T (minpoly F s) = 0)
    (a : IntermediateField.adjoin F ({s} : Set L)) :
    ∃ P : Polynomial F, rmActionFromGenerator s T hs h a = Polynomial.aeval T P := by
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (minpoly F s)
    ((IntermediateField.adjoinRootEquivAdjoin F hs).symm a)
  refine ⟨P,?_⟩
  unfold rmActionFromGenerator
  rw [AlgHom.comp_apply]
  change (Ideal.Quotient.liftₐ _ (Polynomial.aeval T) _)
    ((IntermediateField.adjoinRootEquivAdjoin F hs).symm a) = _
  rw [← hP]
  rfl

end Generator

section ChangeCoefficients
variable {F H A : Type*} [Field F] [Field H] [Algebra F H]
  [Ring A] [Nontrivial A] [Algebra F A] [Algebra H A] [IsScalarTower F H A]

theorem generator_polynomial_change_coefficients (T : A) (P : Polynomial F) :
    Polynomial.aeval T P = Polynomial.aeval T (P.map (algebraMap F H)) := by
  apply Polynomial.aeval_eq_aeval_map
  ext x
  exact (IsScalarTower.algebraMap_apply F H A x).symm

/-- Use the primitive annihilation computed after extending coefficients
to H to construct the action of the original, not completed, RM field. -/
def rmActionFromMappedMinpoly {L : Type*} [Field L] [Algebra F L]
    (s : L) (T : A) (hs : IsIntegral F s)
    (h : Polynomial.aeval T ((minpoly F s).map (algebraMap F H)) = 0) :
    IntermediateField.adjoin F ({s} : Set L) →ₐ[F] A :=
  rmActionFromGenerator s T hs ((generator_polynomial_change_coefficients T (minpoly F s)).trans h)

theorem rmActionFromMappedMinpoly_polynomial {L : Type*} [Field L] [Algebra F L]
    (s : L) (T : A) (hs : IsIntegral F s)
    (h : Polynomial.aeval T ((minpoly F s).map (algebraMap F H)) = 0)
    (a : IntermediateField.adjoin F ({s} : Set L)) :
    ∃ P : Polynomial H, rmActionFromMappedMinpoly s T hs h a = Polynomial.aeval T P := by
  obtain ⟨P,hP⟩ := rmActionFromGenerator_polynomial s T hs
    ((generator_polynomial_change_coefficients T (minpoly F s)).trans h) a
  exact ⟨P.map (algebraMap F H), hP.trans (generator_polynomial_change_coefficients T P)⟩

theorem rmActionFromMappedMinpoly_minpoly {L : Type*} [Field L] [Algebra F L]
    (s : L) (T : A) (hs : IsIntegral F s)
    (h : Polynomial.aeval T ((minpoly F s).map (algebraMap F H)) = 0) :
    minpoly F T = minpoly F s :=
  rm_generator_minpoly s T hs ((generator_polynomial_change_coefficients T (minpoly F s)).trans h)

end ChangeCoefficients

section ActualFactor
variable {K M Fcyc : Type} [Field K] [Field M] [Algebra K M]
  [Field Fcyc] [Algebra ℚ Fcyc]
  {p : ℕ} [Fact (Nat.Prime p)]
variable (J B : AbelianVarietyData K)
variable (i : B.G ⟶ J.G) (q : J.G ⟶ B.G)
variable (TJ : J.G ⟶ J.G) (TB : B.G ⟶ B.G)
variable (m : ℕ) (hm : m ≠ 0)
variable (hs : ∀ x : GeometricPoints (M := M) B.G,
      algebraicPointsBetween J B q (algebraicPointsBetween B J i x) = m • x)
variable (hi : ∀ x : GeometricPoints (M := M) B.G,
      algebraicPointsBetween B J i (algebraicPointsBetween B B TB x) =
      algebraicPointsBetween J J TJ (algebraicPointsBetween B J i x))
variable (s : Fcyc) (hs' : IsIntegral ℚ s)

/-- This is the missing bridge from the geometric primitive CRT image
to the rational minimal polynomial. The projector equality is a real
manuscript dependency: it must be proved for the actual Jacobians,
not replaced by the conclusion of this theorem. -/
theorem actual_primitive_minpoly_from_CRT
    (hproj : letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
             letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
             ((canonicalGeometricMap (M := M) (p := p) B J i).comp
               ((m : ℚ_[p])⁻¹ • canonicalGeometricMap (M := M) (p := p) J B q)).range =
               (Polynomial.aeval (canonicalGeometricMap (M := M) (p := p) J J TJ)
                 ((minpoly ℚ s).map (algebraMap ℚ ℚ_[p]))).ker)
    (hn : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          Nontrivial (GeometricRationalTate (M := M) (p := p) B)) :
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    minpoly ℚ (canonicalGeometricMap (M := M) (p := p) B B TB) = minpoly ℚ s := by
  letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  letI := hn
  have hz := actual_primitive_annihilator (p := p) J B i q TJ TB m hm hs hi
    ((minpoly ℚ s).map (algebraMap ℚ ℚ_[p])) hproj
  exact rmActionFromMappedMinpoly_minpoly s _ hs' hz

end ActualFactor
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36

#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.rmActionFromGenerator_polynomial
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.rmActionFromMappedMinpoly_polynomial
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actual_primitive_minpoly_from_CRT
