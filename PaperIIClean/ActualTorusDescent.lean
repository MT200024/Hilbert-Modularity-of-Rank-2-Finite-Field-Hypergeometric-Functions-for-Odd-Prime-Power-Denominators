import PaperIIClean.ActualSplitTorusRank
import PaperIIClean.PrimitiveRMAssembly

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open scoped TensorProduct

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
noncomputable section
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 200000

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

/-- Relative descent with the actual split-torus rank constructed internally. The geometric RM and ambient identification still require manuscript proof. -/
theorem lemma36_descent_with_actual_torus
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
  exact lemma36_canonical_point_descent rho rm T L U
    (actualSplitTorusRank p U.torus B.dim U.split) ae hg hq hy hr

end FinalRelative
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.lemma36_descent_with_actual_torus
