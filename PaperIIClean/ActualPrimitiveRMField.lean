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
  obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective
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
include hm hs hi hs' in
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

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open Polynomial IntermediateField
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 20000000

section Transport
variable {H W V : Type*} [Field H] [AddCommGroup W] [Module H W]
  [AddCommGroup V] [Module H V]

/-- Transport the actual endomorphism action along the same ambient
Tate comparison, not along an independently chosen representation. -/
def transportTateEnd (e : W ≃ₗ[H] V) : Module.End H W →+* Module.End H V where
  toFun f := e.toLinearMap.comp (f.comp e.symm.toLinearMap)
  map_one' := by ext v; simp [LinearMap.comp_apply]
  map_mul' f g := by ext v; simp [LinearMap.comp_apply, Module.End.mul_apply]
  map_zero' := by ext v; simp [LinearMap.comp_apply]
  map_add' f g := by ext v; simp [LinearMap.comp_apply, map_add]

theorem transportTateEnd_apply (e : W ≃ₗ[H] V) (f : Module.End H W) (x : W) :
    transportTateEnd e f (e x) = e (f x) := by
  change e (f (e.symm (e x))) = e (f x)
  rw [e.symm_apply_apply]

end Transport

section ConstructedRM
variable {K M Fcyc V : Type} [Field K] [Field M] [Algebra K M]
  [Field Fcyc] [Algebra ℚ Fcyc]
  {p : ℕ} [Fact (Nat.Prime p)] [AddCommGroup V] [Module ℚ_[p] V]
  (B : AbelianVarietyData K) (TB : B.G ⟶ B.G)
  (s : Fcyc) (hs : IsIntegral ℚ s)
  (ae : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
        GeometricRationalTate (M := M) (p := p) B ≃ₗ[ℚ_[p]] V)
  (hn : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
        Nontrivial (GeometricRationalTate (M := M) (p := p) B))
  (hz : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
        Polynomial.aeval (canonicalRationalMap p (algebraicPoints (M := M) B TB))
          ((minpoly ℚ s).map (algebraMap ℚ ℚ_[p])) = 0)

def actualTransportedRM :
    IntermediateField.adjoin ℚ ({s} : Set Fcyc) →+* Module.End ℚ_[p] V := by
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  letI := hn
  let r := rmActionFromMappedMinpoly (F := ℚ) (H := ℚ_[p]) s
    (canonicalRationalMap p (algebraicPoints (M := M) B TB)) hs hz
  exact
    { toFun := fun a => transportTateEnd ae (r a)
      map_one' := by rw [map_one, map_one]
      map_mul' := by intro a b; rw [map_mul, map_mul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := by intro a b; rw [map_add, map_add] }

/-- Discharge precisely the polynomial-generation hypothesis hr of
lemma36_descent_with_actual_torus using the constructed RM field.
The actual CRT annihilation hz still comes from the geometric argument. -/
theorem actualTransportedRM_polynomial :
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    ∀ a : IntermediateField.adjoin ℚ ({s} : Set Fcyc), ∃ P : Polynomial ℚ_[p], ∀ x,
      actualTransportedRM B TB s hs ae hn hz a (ae x) = ae (P.eval₂
        (algebraMap ℚ_[p] (Module.End ℚ_[p]
          (GeometricRationalTate (M := M) (p := p) B)))
        (canonicalRationalMap p (algebraicPoints (M := M) B TB)) x) := by
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  letI := hn
  intro a
  let t := canonicalRationalMap p (algebraicPoints (M := M) B TB)
  obtain ⟨P,hP⟩ := rmActionFromMappedMinpoly_polynomial s t hs hz a
  refine ⟨P,?_⟩
  intro x
  change transportTateEnd ae (rmActionFromMappedMinpoly s t hs hz a) (ae x) = _
  rw [transportTateEnd_apply, hP]
  rfl

end ConstructedRM
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actualTransportedRM
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actualTransportedRM_polynomial

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open Polynomial IntermediateField
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 200000
section FinalRelative
variable {K M V Fcyc : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
  {p : ℕ} [Fact (Nat.Prime p)] [Algebra ℚ_[p] K] [Algebra ℚ_[p] M]
  [IsScalarTower ℚ_[p] K M] [CharZero M] [IsAlgClosed M]
  [∀ n : ℕ, HasEnoughRootsOfUnity M (p^n)]
  [Field Fcyc] [Algebra ℚ Fcyc] [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {B : AbelianVarietyData K}
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (T : B.G ⟶ B.G) (s : Fcyc) (hs : IsIntegral ℚ s)
  (L : IntermediateField K M) [FiniteDimensional K L] [IsGalois K L]
  [FiniteDimensional ℚ_[p] L]
  (U : UniformizationPoints B L p)

/-- Both the rank and the polynomial RM generation hypothesis are discharged by the constructed maps. The actual geometric annihilation identity and ambient representation comparison remain explicit manuscript obligations. -/
theorem lemma36_descent_with_constructed_RM
    (ae : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          GeometricRationalTate (M := M) (p := p) B ≃ₗ[ℚ_[p]] V)
    (hg : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          ∀ g x, rho g (ae x) = ae (canonicalRationalMap p (galoisPoints B g) x))
    (hq : ∀ (h : L.fixingSubgroup) t,
      U.quotient (restrictedTorusPoints U h t) = galoisPoints B h.val (U.quotient t))
    (hy : ∀ (h : L.fixingSubgroup) (y : GeometricPoints (M := M) U.torus), y ∈ U.lattice → restrictedTorusPoints U h y = y)
    (hn : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          Nontrivial (GeometricRationalTate (M := M) (p := p) B))
    (hz : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          Polynomial.aeval (canonicalRationalMap p (algebraicPoints (M := M) B T))
            ((minpoly ℚ s).map (algebraMap ℚ ℚ_[p])) = 0) :
    let rm := actualTransportedRM B T s hs ae hn hz
    let hr := actualTransportedRM_polynomial B T s hs ae hn hz
    let chi := actualLocalCyclotomicCharacter p (K := K) (M := M)
    let te := actualSplitTorusRank p U.torus B.dim U.split
    let D := canonicalRaynaudFromEquivariantPoints rho U te ae hg hq hy
    let S := Module13.characterSubspace (fun g => rho g) (L.fixingSubgroup : Set _) chi
    let hn := fixingSubgroup_conjugation L
    let hc := canonical_polynomial_rm_commutes B rho rm T ae hg hr
    Function.Injective (actualRationalInclusion rho chi D) ∧
    (actualRationalPeriod rho chi D).ker = S ∧
    Function.Exact (actualRationalInclusion rho chi D) (actualRationalPeriod rho chi D) ∧
    Function.Surjective (actualRationalPeriod rho chi D) ∧
    (∀ g v, v ∈ S → rho g v ∈ S) ∧
    (∀ a v, v ∈ S → rm a v ∈ S) ∧
    Nonempty ((V ⧸ S) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ] D.U.lattice)) ∧
    (∀ h ∈ L.fixingSubgroup, descendedPeriodRepresentation rho L.fixingSubgroup chi hn h = 1) ∧
    (Set.range (descendedPeriodRepresentation rho L.fixingSubgroup chi hn)).Finite ∧
    (∀ a g x, descendedPeriodRepresentation rho L.fixingSubgroup chi hn g
      (descendedRM rho L.fixingSubgroup chi rm hc a x) =
      descendedRM rho L.fixingSubgroup chi rm hc a
        (descendedPeriodRepresentation rho L.fixingSubgroup chi hn g x)) := by
  exact lemma36_descent_with_actual_torus rho
    (actualTransportedRM B T s hs ae hn hz) T L U ae hg hq hy
    (actualTransportedRM_polynomial B T s hs ae hn hz)

end FinalRelative
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.lemma36_descent_with_constructed_RM
