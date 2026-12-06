import PaperIIClean.ActualPrimitiveJacobianRM
import PaperIIClean.ActualPrimitiveRMField

/-! #37: use the rank of the *same* Raynaud lattice from #36 to
compute the dimension of the intrinsic period quotient with its
constructed completed RM action. The geometric dimension of B and
the global RM map must still be identified with the manuscript. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
open NumberField IsDedekindDomain
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.LocalDegree
open scoped TensorProduct
noncomputable section
universe u
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
variable {A : Type*} [Field A] [NumberField A]
variable (w : HeightOneSpectrum (𝓞 A)) (p : Nat.Primes)
variable [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
local notation "C" => w.adicCompletion A
local instance : Algebra ℚ_[p.1] C := (Module38.padicEmbedding w p).toAlgebra
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ_[p.1] V]
variable (rho : Representation ℚ_[p.1] G V) (H : Subgroup G) (chi : G →* ℚ_[p.1])
local notation "Y" => V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi
variable {K M : Type u} [Field K] [Field M] [Algebra K M]
variable {B : AbelianVarietyData K} {L : IntermediateField K M}

theorem completed_period_rank_from_same_uniformization
    (U : Focus36.UniformizationPoints B L p.1)
    (e : Y ≃ₗ[ℚ_[p.1]] (ℚ_[p.1] ⊗[ℤ] U.lattice))
    (rm : A →+* Module.End ℚ_[p.1] V)
    (hc : ∀ a g v, rho g (rm a v) = rm a (rho g v))
    (hd : Module.finrank ℚ_[p.1] C = Module.finrank ℚ A)
    (hB : B.dim = Module.finrank ℚ A)
    (T : Type*) [Field T] [Algebra C T] :
    letI := actualCompletedPeriodModule w p rho H chi rm hc hd
    Module.finrank C Y = 1 ∧ Module.finrank T (T ⊗[C] Y) = 1 := by
  letI := Module.Free.of_basis U.latticeBasis
  letI := Module.Finite.of_basis U.latticeBasis
  have hy : Module.finrank ℚ_[p.1] Y = Module.finrank ℚ A := by
    rw [e.finrank_eq, Module.finrank_baseChange, Focus36.uniformization_lattice_rank U, hB]
  exact actual_completed_period_rank w p rho H chi rm hc hd hy T

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.completed_period_rank_from_same_uniformization
