import PaperIIClean.RealCyclotomicPrimes
import PaperIIClean.PadicBaseCompletion
import Mathlib

/-! #37: upper bound on the actual completion degree via the
surjective tensor-product comparison from Mathlib's finite-place
completion proof. The opposite inequality, or the exact local
ramification-degree formula, remains an explicit separate obligation. -/
namespace PaperIIClean.Manuscript.LocalDegree
open NumberField IsDedekindDomain
open scoped TensorProduct Valued
noncomputable section
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]
local notation "Kv" => v.adicCompletion K
local notation "Lw" => w.adicCompletion L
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

def completionTensorMap : Kv ⊗[K] L →ₗ[Kv] Lw :=
  (Algebra.TensorProduct.lift (Algebra.algHom Kv Kv Lw)
    (Algebra.algHom K L Lw) (fun _ _ => mul_comm ..)).toLinearMap

theorem completionTensorMap_surjective :
    Function.Surjective (completionTensorMap v w) := by
  have hd : DenseRange (completionTensorMap v w) := by
    apply (w.denseRange_algebraMap L).mono
    rintro _ ⟨l, rfl⟩
    exact ⟨1 ⊗ₜ l, by simp [completionTensorMap, Algebra.algHom]⟩
  rw [← Set.range_eq_univ, ← LinearMap.coe_range,
    ← (completionTensorMap v w).range.closed_of_finiteDimensional.closure_eq]
  exact hd.closure_range

theorem completion_degree_le_global :
    Module.finrank Kv Lw ≤ Module.finrank K L := by
  have h := LinearMap.finrank_le_finrank_of_surjective
    (completionTensorMap v w) (completionTensorMap_surjective v w)
  rw [Module.finrank_baseChange] at h
  exact h

end
end PaperIIClean.Manuscript.LocalDegree
#print axioms PaperIIClean.Manuscript.LocalDegree.completionTensorMap
#print axioms PaperIIClean.Manuscript.LocalDegree.completionTensorMap_surjective
#print axioms PaperIIClean.Manuscript.LocalDegree.completion_degree_le_global
