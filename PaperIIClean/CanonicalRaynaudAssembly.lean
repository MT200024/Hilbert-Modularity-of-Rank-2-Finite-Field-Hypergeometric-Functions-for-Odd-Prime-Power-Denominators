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
    (hy : ∀ (h : L.fixingSubgroup) (y : GeometricPoints (M := M) U.torus), y ∈ U.lattice → restrictedTorusPoints U h y = y) :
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

/-! Final local descent assembly on one geometric Tate space. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 200000

section PolynomialRM
variable {K M V E : Type} [Field K] [Field M] [Algebra K M]
  {p : ℕ} [Fact (Nat.Prime p)] [Field E]
  [AddCommGroup V] [Module ℚ_[p] V]
  (B : AbelianVarietyData K)
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (rm : E →+* Module.End ℚ_[p] V)
  (T : B.G ⟶ B.G)

/-- Algebraic real multiplication in the algebra generated by the
actual symmetric deck map commutes with Galois on the very same
Tate realization. This uses the previously checked polynomial
commutation theorem; no separate commutation hypothesis is required. -/
theorem canonical_polynomial_rm_commutes
    (ae : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          GeometricRationalTate (M := M) (p := p) B ≃ₗ[ℚ_[p]] V)
    (hg : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          ∀ g x, rho g (ae x) = ae (canonicalRationalMap p (galoisPoints B g) x))
    (hr : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          ∀ a : E, ∃ P : Polynomial ℚ_[p], ∀ x,
            rm a (ae x) = ae (P.eval₂
              (algebraMap ℚ_[p] (Module.End ℚ_[p]
                (GeometricRationalTate (M := M) (p := p) B)))
              (canonicalRationalMap p (algebraicPoints (M := M) B T)) x)) :
    ∀ a g v, rho g (rm a v) = rm a (rho g v) := by
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  intro a g v
  obtain ⟨x,rfl⟩ := ae.surjective v
  obtain ⟨P,hP⟩ := hr a
  rw [hP, hg, hg, hP]
  have hc := canonical_rm_polynomial_commutes (p := p) B T g P
  exact congrArg ae (congrArg (fun f : Module.End ℚ_[p]
    (GeometricRationalTate (M := M) (p := p) B) => f x) hc.eq)

end PolynomialRM

section FinalRelative
variable {K M V E : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
  {p : ℕ} [Fact (Nat.Prime p)] [Algebra ℚ_[p] K] [Algebra ℚ_[p] M]
  [IsScalarTower ℚ_[p] K M] [CharZero M] [IsAlgClosed M]
  [∀ n : ℕ, HasEnoughRootsOfUnity M (p^n)]
  [Field E] [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {B : AbelianVarietyData K}
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (rm : E →+* Module.End ℚ_[p] V)
  (T : B.G ⟶ B.G)
  (L : IntermediateField K M) [FiniteDimensional K L] [IsGalois K L]
  [FiniteDimensional ℚ_[p] L]
  (U : UniformizationPoints B L p)

/-- Focused relative candidate for lem:Raynaud-descent.
The uniformization is the cited Raynaud input on actual points;
hq and hy are its equivariance and L-rational lattice clauses.
te is the split torus rank comparison, ae and hg identify the actual
Tate realization, and hr is the algebraic RM identification of
prop:RM-algebraic. The latter manuscript dependency is not certified
by this theorem. All descent deductions use the verified library. -/
theorem lemma36_canonical_point_descent
    (te : letI := canonicalTateModule p (GeometricPoints (M := M) U.torus)
          (ℚ_[p] ⊗[ℤ_[p]] IntegralTorus U) ≃ₗ[ℚ_[p]] (Fin B.dim → ℚ_[p]))
    (ae : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          GeometricRationalTate (M := M) (p := p) B ≃ₗ[ℚ_[p]] V)
    (hg : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          ∀ g x, rho g (ae x) = ae (canonicalRationalMap p (galoisPoints B g) x))
    (hq : ∀ (h : L.fixingSubgroup) t,
      U.quotient (restrictedTorusPoints U h t) = galoisPoints B h.val (U.quotient t))
    (hy : ∀ (h : L.fixingSubgroup) (y : GeometricPoints (M := M) U.torus), y ∈ U.lattice → restrictedTorusPoints U h y = y)
    (hr : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          ∀ a : E, ∃ P : Polynomial ℚ_[p], ∀ x,
            rm a (ae x) = ae (P.eval₂
              (algebraMap ℚ_[p] (Module.End ℚ_[p]
                (GeometricRationalTate (M := M) (p := p) B)))
              (canonicalRationalMap p (algebraicPoints (M := M) B T)) x)) :
    let chi := actualLocalCyclotomicCharacter p (K := K) (M := M)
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
  dsimp only
  let chi := actualLocalCyclotomicCharacter p (K := K) (M := M)
  let D := canonicalRaynaudFromEquivariantPoints rho U te ae hg hq hy
  have hc := canonical_polynomial_rm_commutes B rho rm T ae hg hr
  obtain ⟨hi,_,hq'⟩ := transported_raynaud_exact rho chi D
  obtain ⟨hk,he,hg',hr',hw,ht,hfin,hcomm⟩ :=
    lemma36_rational_descent_candidate rho chi L D
      (actualCompatibleCyclotomicTower p) rm hc
  exact ⟨hi,hk,he,hq',hg',hr',hw,ht,hfin,hcomm⟩

end FinalRelative
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36

#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonical_polynomial_rm_commutes
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.lemma36_canonical_point_descent
