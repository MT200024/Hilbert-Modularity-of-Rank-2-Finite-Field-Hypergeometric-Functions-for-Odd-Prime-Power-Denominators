import Weil.AlgebraicGeometry.EtaleCohomology.Trace.DeligneWeilConjecture

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology IntermediateField Polynomial
noncomputable section
universe u
namespace PaperII.NativeWeil

/-- Specialize actual degree-one etale cohomology purity over a finite field.
The smooth proper model must be supplied, not a formal surrogate. -/
theorem curve_degree_one_purity (B : BigEtaleSite.{u}) {k : Type u}
    [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ℓ ≠ ringChar k)]
    (S : B.Scheme) (f : S.1 ⟶ Spec (.of k)) [IsProper f] [Smooth f]
    (μ : AlgebraicClosure ℚ_[ℓ])
    (hμ : aeval μ (Weil.rationalFrobenius B S f ℓ 1).charpoly = 0)
    (ι : ℚ⟮μ⟯ →+* ℂ) :
    ‖ι (AdjoinSimple.gen ℚ μ)‖ = (Fintype.card k : ℝ) ^ ((1 : ℝ) / 2) := by
  simpa using Weil.norm_eq_of_aeval_charpoly_rationalFrobenius_eq_zero B S f 1 μ hμ ι

end PaperII.NativeWeil
