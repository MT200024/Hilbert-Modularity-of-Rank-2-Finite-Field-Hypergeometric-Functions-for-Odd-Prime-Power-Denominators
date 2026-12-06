import PaperIIClean.CertificationCompletedRM37
import PaperIIClean.ActualCompletionDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Construct the actual Q_p tensor-to-completion algebra
equivalence using the proven real cyclotomic local degree,
dense image of the global field, and finite-dimensionality. -/
namespace PaperIIClean.Manuscript.LocalDegree
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
variable {K : Type*} [Field K] [NumberField K]
variable (w : HeightOneSpectrum (𝓞 K)) (p : Nat.Primes)
variable [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
local notation "C" => w.adicCompletion K
local instance : Algebra ℚ_[p.1] C := (Module38.padicEmbedding w p).toAlgebra
local instance : IsScalarTower ℚ ℚ_[p.1] C :=
  IsScalarTower.of_algebraMap_eq fun r =>
    (RingHom.map_rat_algebraMap (Module38.padicEmbedding w p) r).symm
local instance : ContinuousSMul ℚ_[p.1] C where
  continuous_smul := by
    let v : HeightOneSpectrum (𝓞 ℚ) := Module33.restrictedPrime w
    letI : v.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ)) :=
      Module33.restrictedPrime_above p.1 w
    letI : w.asIdeal.LiesOver v.asIdeal := Module33.restrictedPrime_liesOver w
    change Continuous (fun x : ℚ_[p.1] × C =>
      Module38.padicEmbedding w p x.1 * x.2)
    have hc : Continuous (Module38.padicEmbedding w p) :=
      (Module33.continuous_completionMap v w).comp
        (Module38.rationalCompletionEquiv v p).continuous
    exact (hc.comp continuous_fst).mul continuous_snd

def actualPadicTensorMap : ℚ_[p.1] ⊗[ℚ] K →ₐ[ℚ_[p.1]] C :=
  AlgHom.liftEquiv ℚ ℚ_[p.1] K C (Algebra.algHom ℚ K C)

theorem actualPadicTensorMap_surjective :
    Function.Surjective (actualPadicTensorMap w p) := by
  letI : Module.Finite ℚ_[p.1] C := Module38.padicEmbedding_finite w p
  let f := (actualPadicTensorMap w p).toLinearMap
  have hd : DenseRange f := by
    apply (w.denseRange_algebraMap K).mono
    rintro _ ⟨x,rfl⟩
    exact ⟨1 ⊗ₜ[ℚ] x, by simp [f,actualPadicTensorMap,Algebra.algHom]⟩
  change Function.Surjective f
  rw [← Set.range_eq_univ, ← LinearMap.coe_range,
    ← f.range.closed_of_finiteDimensional.closure_eq]
  exact hd.closure_range

def actualPadicTensorEquiv
    (hd : Module.finrank ℚ_[p.1] C = Module.finrank ℚ K) :
    ℚ_[p.1] ⊗[ℚ] K ≃ₐ[ℚ_[p.1]] C := by
  letI : Module.Finite ℚ_[p.1] C := Module38.padicEmbedding_finite w p
  let f := actualPadicTensorMap w p
  have hdim : Module.finrank ℚ_[p.1] (ℚ_[p.1] ⊗[ℚ] K) =
      Module.finrank ℚ_[p.1] C := by rw [Module.finrank_baseChange,hd]
  have hs := actualPadicTensorMap_surjective w p
  have hi : Function.Injective f.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs
  exact AlgEquiv.ofBijective f ⟨hi,hs⟩

theorem actualPadicTensorEquiv_on_global
    (hd : Module.finrank ℚ_[p.1] C = Module.finrank ℚ K) (x : K) :
    actualPadicTensorEquiv w p hd (1 ⊗ₜ[ℚ] x) = algebraMap K C x := by
  simp [actualPadicTensorEquiv,actualPadicTensorMap,Algebra.algHom]

section Real
variable (a : ℕ) (L : Type*) [Field L] [NumberField L]
  [IsCyclotomicExtension {p.1^(a+1)} ℚ L]
local instance : NeZero (p.1^(a+1)) := ⟨pow_ne_zero _ p.2.ne_zero⟩
variable (u : HeightOneSpectrum (𝓞 (Module44.realCyclotomicField (p.1^(a+1)) L)))
  [u.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
local instance : Algebra ℚ_[p.1] (u.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) L)) :=
  (Module38.padicEmbedding u p).toAlgebra

def realCyclotomicCompletionTensorEquiv (hN : 2 < p.1^(a+1)) :
    ℚ_[p.1] ⊗[ℚ] (Module44.realCyclotomicField (p.1^(a+1)) L) ≃ₐ[ℚ_[p.1]] u.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) L) :=
  actualPadicTensorEquiv u p
    ((Module46.real_padic_completion_degree p a L u hN).trans
      (Module44.real_global_degree (p.1^(a+1)) L hN).symm)

end Real
end
end PaperIIClean.Manuscript.LocalDegree
#print axioms PaperIIClean.Manuscript.LocalDegree.realCyclotomicCompletionTensorEquiv
#print axioms PaperIIClean.Manuscript.LocalDegree.actualPadicTensorEquiv_on_global
