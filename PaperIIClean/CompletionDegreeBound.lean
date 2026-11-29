import PaperIIClean.RealCyclotomicPrimes
import PaperIIClean.PadicBaseCompletion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The upper bound on the degree of the actual adic completion follows
from the dense, surjective tensor-product map used in Mathlib's
finite-place finiteness proof. No equality of local and global degrees
is assumed. -/
namespace PaperIIClean.Module46
open NumberField IsDedekindDomain
open scoped TensorProduct Valued
noncomputable section

section General
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
variable [w.asIdeal.LiesOver v.asIdeal]
local notation "Kv" => (v.adicCompletion K)
local notation "Lw" => (w.adicCompletion L)

local instance : Algebra Kv Lw := Module33.completionAlgebra v w
local instance : IsScalarTower K Kv Lw := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change algebraMap K Lw x = Module33.completionMap v w (algebraMap K Kv x)
  rw [Module33.completionMap_algebraMap, IsScalarTower.algebraMap_apply K L Lw]

local instance : ContinuousSMul Kv Lw where
  continuous_smul := by
    change Continuous (fun x : Kv × Lw => Module33.completionMap v w x.1 * x.2)
    exact ((Module33.continuous_completionMap v w).comp continuous_fst).mul continuous_snd

/-- Completing a number field at a specified place does not increase
its degree over the completion of the base field. -/
theorem completion_finrank_le_global :
    Module.finrank Kv Lw ≤ Module.finrank K L := by
  let Φ : Kv ⊗[K] L →ₗ[Kv] Lw :=
    (Algebra.TensorProduct.lift (Algebra.algHom Kv Kv Lw)
      (Algebra.algHom K L Lw) (fun _ _ ↦ mul_comm ..)).toLinearMap
  have h_dense : DenseRange Φ := by
    apply (w.denseRange_algebraMap L).mono
    rintro _ ⟨l, rfl⟩
    exact ⟨1 ⊗ₜ l, by simp [Φ, Algebra.algHom]⟩
  have hsurj : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.closed_of_finiteDimensional.closure_eq]
    exact h_dense.closure_range
  have hr := LinearMap.range_eq_top.mpr hsurj
  have hd := Φ.finrank_range_add_finrank_ker
  rw [hr, Submodule.finrank_top, Module.finrank_baseChange] at hd
  omega

end General

section Real
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p^(a+1)} ℚ F]
local instance : NeZero (p^(a+1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
local notation "K" => (Module44.realCyclotomicField (p^(a+1)) F)
variable (w : HeightOneSpectrum (𝓞 K))
variable [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
local notation "v" => (Module33.restrictedPrime (K := ℚ) w)

/-- The actual real-cyclotomic completion over the restricted rational
completion has dimension at most half the totient. Module38 identifies
that rational completion with Q_p. The reverse inequality is separate. -/
theorem real_completion_upper_bound (hN : 2 < p^(a+1)) :
    letI := Module33.completionAlgebra v w
    Module.finrank ((v).adicCompletion ℚ) (w.adicCompletion K) ≤
      (p^(a+1)).totient / 2 := by
  letI := Module33.completionAlgebra v w
  rw [← Module44.real_global_degree (p^(a+1)) F hN]
  exact completion_finrank_le_global v w

end Real
end
end PaperIIClean.Module46
