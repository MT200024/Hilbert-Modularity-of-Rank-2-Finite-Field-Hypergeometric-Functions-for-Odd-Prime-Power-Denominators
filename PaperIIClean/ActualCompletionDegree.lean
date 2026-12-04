import PaperIIClean.CompletionDegreeBound
import PaperIIClean.RaynaudDescent
import Mathlib

/-! The completion tensor map gives the local degree upper bound.
Module 46 computes the exact degree over the standard p-adic field.
We use it to compute the coefficient rank of a rationalized period lattice. -/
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
    (completionTensorMap_surjective v w)
  rw [Module.finrank_baseChange] at h
  exact h

end
end PaperIIClean.Manuscript.LocalDegree
#print axioms PaperIIClean.Manuscript.LocalDegree.completionTensorMap
#print axioms PaperIIClean.Manuscript.LocalDegree.completionTensorMap_surjective
#print axioms PaperIIClean.Manuscript.LocalDegree.completion_degree_le_global


/-! Specialize the completion comparison to the actual p-adic embedding
and to the actual symmetric-generator cyclotomic subfield. -/
namespace PaperIIClean.Manuscript.LocalDegree
open NumberField IsDedekindDomain
noncomputable section
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
section Padic
variable {L : Type*} [Field L] [NumberField L]
variable (w : HeightOneSpectrum (𝓞 L)) (p : Nat.Primes)
variable [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
local notation "v" => Module33.restrictedPrime (K := ℚ) w
local instance : (v).asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ)) :=
  Module33.restrictedPrime_above p.1 w
local instance : Algebra ((v).adicCompletion ℚ) (w.adicCompletion L) :=
  Module33.completionAlgebra v w
local instance : Algebra ℚ_[p.1] (w.adicCompletion L) :=
  (Module38.padicEmbedding w p).toAlgebra

theorem padic_degree_eq_rational_completion_degree :
    Module.finrank ℚ_[p.1] (w.adicCompletion L) =
      Module.finrank ((v).adicCompletion ℚ) (w.adicCompletion L) := by
  exact Algebra.finrank_eq_of_equiv_equiv
    (Module38.rationalCompletionEquiv v p).toAlgEquiv.toRingEquiv
    (RingEquiv.refl (w.adicCompletion L)) (by rfl)

theorem actual_padic_degree_le_global :
    Module.finrank ℚ_[p.1] (w.adicCompletion L) ≤ Module.finrank ℚ L := by
  rw [padic_degree_eq_rational_completion_degree w p]
  exact completion_degree_le_global v w

end Padic
section Real
variable (p : Nat.Primes) (a : ℕ)
variable (F : Type*) [Field F] [NumberField F]
  [IsCyclotomicExtension {p.1^(a+1)} ℚ F]
local instance : NeZero (p.1^(a+1)) := ⟨pow_ne_zero _ p.2.ne_zero⟩
variable (w : HeightOneSpectrum (𝓞 (Module44.realCyclotomicField (p.1^(a+1)) F)))
  [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
local instance : Algebra ℚ_[p.1] (w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) :=
  (Module38.padicEmbedding w p).toAlgebra

theorem actual_real_completion_degree_upper (hN : 2 < p.1^(a+1)) :
    Module.finrank ℚ_[p.1] (w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) ≤ (p.1^(a+1)).totient/2 := by
  rw [← Module44.real_global_degree (p.1^(a+1)) F hN]
  exact actual_padic_degree_le_global w p

open scoped TensorProduct
open PaperIIClean.Module44 (realCyclotomicField)

/-- A free period lattice of the prescribed integral rank gives a line over the real
cyclotomic completion and after any coefficient extension. The geometric construction
of the lattice, its integral rank, and the compatible action are inputs to this step. -/
theorem period_rank_one_of_lattice_rank
    (hN : 2 < p.1^(a+1))
    (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hΛ : Module.finrank ℤ Λ = (p.1^(a+1)).totient / 2)
    [Module (w.adicCompletion (realCyclotomicField (p.1^(a+1)) F)) (ℚ_[p.1] ⊗[ℤ] Λ)]
    [IsScalarTower ℚ_[p.1] (w.adicCompletion (realCyclotomicField (p.1^(a+1)) F))
      (ℚ_[p.1] ⊗[ℤ] Λ)]
    (L : Type*) [Field L] [Algebra (w.adicCompletion (realCyclotomicField (p.1^(a+1)) F)) L] :
    Module.finrank (w.adicCompletion (realCyclotomicField (p.1^(a+1)) F))
      (ℚ_[p.1] ⊗[ℤ] Λ) = 1 ∧
    Module.finrank L
      (L ⊗[w.adicCompletion (realCyclotomicField (p.1^(a+1)) F)] (ℚ_[p.1] ⊗[ℤ] Λ)) = 1 := by
  have hdegree : Module.finrank ℚ_[p.1] (w.adicCompletion (realCyclotomicField (p.1^(a+1)) F)) =
      (p.1^(a+1)).totient / 2 :=
    Module46.real_padic_completion_degree p a F w hN
  have hpos : 0 < Module.finrank ℚ_[p.1] (w.adicCompletion (realCyclotomicField (p.1^(a+1)) F)) := by
    rw [hdegree, ← Module44.real_global_degree (p.1^(a+1)) F hN]
    exact Module.finrank_pos
  have hdim : Module.finrank ℚ_[p.1] (ℚ_[p.1] ⊗[ℤ] Λ) =
      Module.finrank ℚ_[p.1] (w.adicCompletion (realCyclotomicField (p.1^(a+1)) F)) := by
    rw [Module.finrank_baseChange, hΛ, hdegree]
  exact PaperIIClean.Manuscript.RaynaudPeriod.period_rank_one_all_coefficients (L := L) hpos hdim

end Real
end
end PaperIIClean.Manuscript.LocalDegree
#print axioms PaperIIClean.Manuscript.LocalDegree.padic_degree_eq_rational_completion_degree
#print axioms PaperIIClean.Manuscript.LocalDegree.actual_padic_degree_le_global
#print axioms PaperIIClean.Manuscript.LocalDegree.actual_real_completion_degree_upper
#print axioms PaperIIClean.Manuscript.LocalDegree.period_rank_one_of_lattice_rank
