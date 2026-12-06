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
local notation "K" => Module44.realCyclotomicField (p.1^(a+1)) F
variable (w : HeightOneSpectrum (𝓞 K))
  [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
local notation "Kv" => w.adicCompletion K
local instance : Algebra ℚ_[p.1] Kv := (Module38.padicEmbedding w p).toAlgebra

theorem descended_period_rank_one
    (hN : 2 < p.1^(a+1))
    (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hΛ : Module.finrank ℤ Λ = (p.1^(a+1)).totient / 2)
    {Y : Type*} [AddCommGroup Y] [Module ℚ_[p.1] Y] [Module Kv Y]
    [IsScalarTower ℚ_[p.1] Kv Y]
    (e : Y ≃ₗ[ℚ_[p.1]] (ℚ_[p.1] ⊗[ℤ] Λ))
    (L : Type*) [Field L] [Algebra Kv L] :
    Module.finrank Kv Y = 1 ∧ Module.finrank L (L ⊗[Kv] Y) = 1 := by
  have hd := Module46.real_padic_completion_degree p a F w hN
  have hp : 0 < Module.finrank ℚ_[p.1] Kv := by
    rw [hd, ← Module44.real_global_degree (p.1^(a+1)) F hN]
    exact Module.finrank_pos
  have hy : Module.finrank ℚ_[p.1] Y = Module.finrank ℚ_[p.1] Kv := by
    rw [e.finrank_eq, Module.finrank_baseChange, hΛ, hd]
  exact PaperIIClean.Manuscript.RaynaudPeriod.period_rank_one_all_coefficients
    (L := L) hp hy

end
end PaperIIClean.Manuscript.LocalDegree
#print axioms PaperIIClean.Manuscript.LocalDegree.descended_period_rank_one
