import PaperIIClean.FinalPeriod37
import PaperIIClean.ActualRaynaudQuotient

/-! #37: obtain the integral lattice rank from the basis of the
same uniformization's lattice, and transport it to the rational
period space. The completed RM action and primitive dimension
comparison must still be supplied on the actual factor. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open PaperIIClean.Manuscript.ToricFactor.Focus34
noncomputable section
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 2048
variable {K M : Type u} [Field K] [Field M] [Algebra K M]
variable {p : ℕ} [Fact (Nat.Prime p)]

theorem uniformization_lattice_rank
    {B : AbelianVarietyData K} {L : IntermediateField K M}
    (U : UniformizationPoints B L p) :
    Module.finrank ℤ U.lattice = B.dim := by
  rw [Module.finrank_eq_card_basis U.latticeBasis, Fintype.card_fin]

theorem uniformization_period_rank
    {B : AbelianVarietyData K} {L : IntermediateField K M}
    (U : UniformizationPoints B L p)
    {E T Y : Type*} [Field E] [Field T] [Algebra ℚ_[p] E]
    [Algebra E T] [AddCommGroup Y] [Module ℚ_[p] Y] [Module E Y]
    [IsScalarTower ℚ_[p] E Y]
    (e : Y ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ] U.lattice))
    (hd : 0 < Module.finrank ℚ_[p] E)
    (hB : B.dim = Module.finrank ℚ_[p] E) :
    Module.finrank E Y = 1 ∧
    Module.finrank T (T ⊗[E] Y) = 1 := by
  letI := Module.Free.of_basis U.latticeBasis
  letI := Module.Finite.of_basis U.latticeBasis
  have hy : Module.finrank ℚ_[p] Y = Module.finrank ℚ_[p] E := by
    rw [e.finrank_eq, Module.finrank_baseChange, uniformization_lattice_rank U, hB]
  exact period_rank_one_all_coefficients (L := T) hd hy

end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.uniformization_lattice_rank
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.uniformization_period_rank
