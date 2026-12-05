import PaperIIClean.ActualRaynaudQuotient

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.RaynaudNaturality
open scoped TensorProduct

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000

section CanonicalAssembly
variable {K M V : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
  {p : ℕ} [Fact (Nat.Prime p)] [AddCommGroup V] [Module ℚ_[p] V]
  {B : AbelianVarietyData K} {L : IntermediateField K M}
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (chi : (M ≃ₐ[K] M) →* ℚ_[p])
  (U : UniformizationPoints B L p)

/-- Only the actual torus coordinates, ambient identification and the two
Galois comparisons remain. All three scalar modules, both map-linearity
proofs and the rational lattice comparison are supplied by Run 510.
The geometric uniformization is the original cited Raynaud input. -/
def canonicalRaynaudData
    (te : letI := canonicalTateModule p (GeometricPoints (M := M) U.torus)
          (ℚ_[p] ⊗[ℤ_[p]] IntegralTorus U) ≃ₗ[ℚ_[p]] (Fin B.dim → ℚ_[p]))
    (ae : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          (ℚ_[p] ⊗[ℤ_[p]] IntegralAbelian U) ≃ₗ[ℚ_[p]] V)
    (ht : letI := canonicalTateModule p (GeometricPoints (M := M) U.torus)
          letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          ∀ h ∈ L.fixingSubgroup, ∀ x : ℚ_[p] ⊗[ℤ_[p]] IntegralTorus U,
            rho h (ae (((integralToricLinear U (canonicalTateMap_smul p U.quotient)).baseChange ℚ_[p]) x)) =
              chi h • ae (((integralToricLinear U (canonicalTateMap_smul p U.quotient)).baseChange ℚ_[p]) x))
    (hy : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          letI := canonicalPeriodModule p U.lattice
          ∀ h ∈ L.fixingSubgroup, ∀ v : V,
            rationalPeriodToLattice U
              (canonicalPeriodMap_smul p U.quotient U.lattice U.quotientKer U.quotientSurj)
              (canonicalCompletedLatticeRationalEquiv p U.lattice U.latticeBasis)
              (ae.symm (rho h v)) =
            rationalPeriodToLattice U
              (canonicalPeriodMap_smul p U.quotient U.lattice U.quotientKer U.quotientSurj)
              (canonicalCompletedLatticeRationalEquiv p U.lattice U.latticeBasis)
              (ae.symm v)) :
    RationalUniformizationData (B := B) (L := L) rho chi := by
  letI := canonicalTateModule p (GeometricPoints (M := M) U.torus)
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  letI := canonicalPeriodModule p U.lattice
  exact {
    U := U
    torusModule := canonicalTateModule p (GeometricPoints (M := M) U.torus)
    abelianModule := canonicalTateModule p (GeometricPoints (M := M) B.G)
    periodModule := canonicalPeriodModule p U.lattice
    hi := canonicalTateMap_smul p U.quotient
    hq := canonicalPeriodMap_smul p U.quotient U.lattice U.quotientKer U.quotientSurj
    latticeEquiv := canonicalCompletedLatticeRationalEquiv p U.lattice U.latticeBasis
    torusEquiv := te
    ambientEquiv := ae
    torusAction := ht
    periodAction := hy }

end CanonicalAssembly

section CanonicalActions
variable {K M V E : Type} [Field K] [Field M] [Algebra K M]
  {p : ℕ} [Fact (Nat.Prime p)] [Field E]
  [AddCommGroup V] [Module ℚ_[p] V]
  (B : AbelianVarietyData K)
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (rm : E →+* Module.End ℚ_[p] V)

/-- The geometric action comparison no longer asks for two independent
linearity hypotheses. Agreement with the actual manuscript representation
and actual rational endomorphisms remains to be proved. -/
def canonicalGeometricActions
    (ae : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          GeometricRationalTate (M := M) (p := p) B ≃ₗ[ℚ_[p]] V)
    (hg : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          ∀ g x, rho g (ae x) = ae (canonicalRationalMap p (galoisPoints B g) x))
    (hr : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          ∀ a : E, ∃ (c : ℚ_[p]) (f : B.G ⟶ B.G), ∀ x,
            rm a (ae x) = c • ae (canonicalRationalMap p (algebraicPoints (M := M) B f) x)) :
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    GeometricActionComparison B rho rm := by
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  exact {
    ambient := ae
    galoisLinear := fun g => canonicalTateAction_smul p (galoisPoints B g)
    endLinear := fun f => canonicalTateAction_smul p (algebraicPoints (M := M) B f)
    galoisAgrees := hg
    rmAgrees := hr }

end CanonicalActions
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36

#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalRaynaudData
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalGeometricActions
