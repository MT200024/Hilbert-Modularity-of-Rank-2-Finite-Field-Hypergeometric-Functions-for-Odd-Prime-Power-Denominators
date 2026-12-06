import PaperIIClean.ActualCompletionDegree
import PaperIIClean.ActualPrimitiveRMField

/-! The rank calculation on the descended quotient, using the actual
local degree theorem and the lattice comparison, rather than an independent
assumption about the dimension of the quotient. The geometric rank of the
period lattice and extension of RM to the completion remain explicit. -/
namespace PaperIIClean.Manuscript.LocalDegree
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
variable (p : Nat.Primes) (a : ℕ) (F : Type*) [Field F] [NumberField F]
  [IsCyclotomicExtension {p.1^(a+1)} ℚ F]
local instance : NeZero (p.1^(a+1)) := ⟨pow_ne_zero _ p.2.ne_zero⟩
variable (w : HeightOneSpectrum (𝓞 (Module44.realCyclotomicField (p.1^(a+1)) F)))
  [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
local instance : Algebra ℚ_[p.1] (w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) := (Module38.padicEmbedding w p).toAlgebra

theorem descended_period_rank_one
    (hN : 2 < p.1^(a+1))
    (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hΛ : Module.finrank ℤ Λ = (p.1^(a+1)).totient / 2)
    {Y : Type*} [AddCommGroup Y] [Module ℚ_[p.1] Y] [Module (w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) Y]
    [IsScalarTower ℚ_[p.1] (w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) Y]
    (e : Y ≃ₗ[ℚ_[p.1]] (ℚ_[p.1] ⊗[ℤ] Λ))
    (L : Type*) [Field L] [Algebra (w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) L] :
    Module.finrank (w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) Y = 1 ∧ Module.finrank L (L ⊗[(w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F))] Y) = 1 := by
  have hd := Module46.real_padic_completion_degree p a F w hN
  have hp : 0 < Module.finrank ℚ_[p.1] (w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) := by
    rw [hd, ← Module44.real_global_degree (p.1^(a+1)) F hN]
    exact Module.finrank_pos
  have hy : Module.finrank ℚ_[p.1] Y = Module.finrank ℚ_[p.1] (w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) := by
    rw [e.finrank_eq, Module.finrank_baseChange, hΛ, hd]
  exact PaperIIClean.Manuscript.RaynaudPeriod.period_rank_one_all_coefficients
    (L := L) hp hy

end
end PaperIIClean.Manuscript.LocalDegree
#print axioms PaperIIClean.Manuscript.LocalDegree.descended_period_rank_one
