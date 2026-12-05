import PaperIIClean.ActualRaynaudEquivariance
import PaperIIClean.ActualPrimitiveFactor
import PaperIIClean.ActualRMIdentification

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.RaynaudNaturality
open scoped TensorProduct

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
noncomputable section
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 200000

section GeometricAssembly
variable {K M V : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
  {p : ℕ} [Fact (Nat.Prime p)] [Algebra ℚ_[p] K] [Algebra ℚ_[p] M]
  [IsScalarTower ℚ_[p] K M] [∀ n : ℕ, HasEnoughRootsOfUnity M (p^n)]
  [AddCommGroup V] [Module ℚ_[p] V]
  {B : AbelianVarietyData K} {L : IntermediateField K M}
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (U : UniformizationPoints B L p)

/-- The exact restricted action is obtained from the canonical
fixing-subgroup equivalence; no independent local action is chosen. -/
def restrictedTorusPoints (h : L.fixingSubgroup) :
    GeometricPoints (M := M) U.torus →+ GeometricPoints (M := M) U.torus :=
  torusGaloisPoints U.torus (L.fixingSubgroupEquiv h)

/-- The inputs here are the actual equivariant point uniformization and
the L-rational lattice (SGA7 IX (14.2.2)), together with the geometric
Tate identifications. The cyclotomic toric action and trivial rational
period action are proved from these inputs, not extra hypotheses. -/
def canonicalRaynaudFromEquivariantPoints
    (te : letI := canonicalTateModule p (GeometricPoints (M := M) U.torus)
          (ℚ_[p] ⊗[ℤ_[p]] IntegralTorus U) ≃ₗ[ℚ_[p]] (Fin B.dim → ℚ_[p]))
    (ae : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          (ℚ_[p] ⊗[ℤ_[p]] IntegralAbelian U) ≃ₗ[ℚ_[p]] V)
    (hg : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          ∀ g x, rho g (ae x) = ae (canonicalRationalMap p (galoisPoints B g) x))
    (hq : ∀ (h : L.fixingSubgroup) t,
      U.quotient (restrictedTorusPoints U h t) = galoisPoints B h.val (U.quotient t))
    (hy : ∀ (h : L.fixingSubgroup) y ∈ U.lattice, restrictedTorusPoints U h y = y) :
    RationalUniformizationData (B := B) (L := L) rho
      (actualLocalCyclotomicCharacter p (K := K) (M := M)) := by
  letI := canonicalTateModule p (GeometricPoints (M := M) U.torus)
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  letI := canonicalPeriodModule p U.lattice
  refine canonicalRaynaudData rho (actualLocalCyclotomicCharacter p) U te ae ?_ ?_
  · intro h hh x
    let f := restrictedTorusPoints U ⟨h,hh⟩
    let a := galoisPoints B h
    have hcomm : a.comp U.quotient = U.quotient.comp f := by
      apply AddMonoidHom.ext
      intro t
      exact (hq ⟨h,hh⟩ t).symm
    have hR : (canonicalRationalMap p a).comp (canonicalRationalMap p U.quotient) =
        (canonicalRationalMap p U.quotient).comp (canonicalRationalMap p f) := by
      rw [← canonicalRationalMap_comp, ← canonicalRationalMap_comp, hcomm]
    have hf : canonicalRationalMap p f =
        actualLocalCyclotomicCharacter p h • LinearMap.id := by
      exact actual_split_torus_cyclotomic U.torus B.dim U.split p
        (L.fixingSubgroupEquiv ⟨h,hh⟩)
    change rho h (ae (canonicalRationalMap p U.quotient x)) =
      actualLocalCyclotomicCharacter p h • ae (canonicalRationalMap p U.quotient x)
    rw [hg]
    change ae (canonicalRationalMap p a (canonicalRationalMap p U.quotient x)) = _
    rw [show canonicalRationalMap p a (canonicalRationalMap p U.quotient x) =
      canonicalRationalMap p U.quotient (canonicalRationalMap p f x) from
      LinearMap.congr_fun hR x, hf]
    simp
  · intro h hh v
    obtain ⟨x, rfl⟩ := ae.surjective v
    let f := restrictedTorusPoints U ⟨h,hh⟩
    let a := galoisPoints B h
    rw [hg, ae.symm_apply_apply, ae.symm_apply_apply]
    let e := canonicalCompletedLatticeRationalEquiv p U.lattice U.latticeBasis
    let q := canonicalPeriodLinearMap p U.quotient U.lattice U.quotientKer U.quotientSurj
    change e (q.baseChange ℚ_[p] (canonicalRationalMap p a x)) =
      e (q.baseChange ℚ_[p] x)
    have h := fixed_lattice_rational_period p U.quotient U.lattice
      U.quotientKer U.quotientSurj f a (hy ⟨h,hh⟩) (hq ⟨h,hh⟩)
    exact congrArg e (LinearMap.congr_fun h x)

end GeometricAssembly

section Composite
variable {K M V : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
  {p : ℕ} [Fact (Nat.Prime p)] [Algebra ℚ_[p] K] [Algebra ℚ_[p] M]
  [IsScalarTower ℚ_[p] K M] [CharZero M] [IsAlgClosed M]
  [∀ n : ℕ, HasEnoughRootsOfUnity M (p^n)]
  [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {B : AbelianVarietyData K}
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)

/-- Independence on the common actual Tate representation follows using
the already proved compositum comparison and the actual cyclotomic tower.
It no longer asks for three separate character-nontriviality hypotheses. -/
theorem canonical_split_field_independence
    (L J : IntermediateField K M)
    [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] J]
    [FiniteDimensional ℚ_[p] (L ⊔ J : IntermediateField K M)]
    (D : RationalUniformizationData (B := B) (L := L) rho (actualLocalCyclotomicCharacter p))
    (E : RationalUniformizationData (B := B) (L := J) rho (actualLocalCyclotomicCharacter p))
    (C : RationalUniformizationData (B := B) (L := L ⊔ J) rho (actualLocalCyclotomicCharacter p)) :
    (actualRationalPeriod rho (actualLocalCyclotomicCharacter p) D).ker =
      (actualRationalPeriod rho (actualLocalCyclotomicCharacter p) E).ker := by
  let tower := actualCompatibleCyclotomicTower p (K := K) (M := M)
  exact independent_actual_compositum rho (actualLocalCyclotomicCharacter p) L J B.dim
    (comparisonFromActualRational rho _ D) (comparisonFromActualRational rho _ E)
    (comparisonFromActualRational rho _ C)
    (cyclotomic_nontrivial_on_fixingSubgroup (Fact.out : Nat.Prime p).two_le tower L)
    (cyclotomic_nontrivial_on_fixingSubgroup (Fact.out : Nat.Prime p).two_le tower J)
    (cyclotomic_nontrivial_on_fixingSubgroup (Fact.out : Nat.Prime p).two_le tower (L ⊔ J))

end Composite
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.restrictedTorusPoints
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalRaynaudFromEquivariantPoints
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonical_split_field_independence
