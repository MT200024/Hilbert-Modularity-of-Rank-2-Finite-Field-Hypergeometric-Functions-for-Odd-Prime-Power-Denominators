import PaperIIClean.CuspValuedCompletion
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! The finite local extension used in the simultaneous-scale construction.
The lower map is constructed by functoriality of the actual uniform completion.
See the manuscript's cyclotomic local facts and the two cusp-splitting proofs.
This file does not assert the geometric or automorphic conclusions. -/
namespace PaperIIClean.Module33
open NumberField IsDedekindDomain WithZero
open scoped Topology
noncomputable section

section Completion
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L]

/-- Restrict a height-one prime through the integral extension of integer rings. -/
def restrictedPrime (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 K) :=
  HeightOneSpectrum.under (𝓞 K) w

instance restrictedPrime_liesOver (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.LiesOver (restrictedPrime (K := K) w).asIdeal := ⟨rfl⟩

theorem restrictedPrime_above (p : ℕ) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))] :
    (restrictedPrime (K := K) w).asIdeal.LiesOver
      (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  exact Ideal.LiesOver.tower_bot w.asIdeal (restrictedPrime (K := K) w).asIdeal _

variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
variable [w.asIdeal.LiesOver v.asIdeal]
local notation "Kv" => v.adicCompletion K
local notation "Lw" => w.adicCompletion L
local notation "f" => (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))

/-- Extend the global inclusion using uniform continuity supplied by ramification. -/
def completionMap : Kv →+* Lw :=
  ((HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
    (UniformSpace.Completion.mapRingHom f
      (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K := K) (L := L) (v := v) (w := w)).continuous)).comp
    (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom

theorem continuous_completionMap : Continuous (completionMap v w) := by
  exact (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L w).comp
    (UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v))

/-- The square with the two global embeddings commutes. -/
theorem completionMap_algebraMap (x : K) :
    completionMap v w (algebraMap K Kv x) =
      algebraMap L Lw (algebraMap K L x) := by
  apply HeightOneSpectrum.adicCompletion.ext
  change UniformSpace.Completion.mapRingHom f
      (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K := K) (L := L) (v := v) (w := w)).continuous
      (↑(WithVal.toVal (v.valuation K) x)) =
    ↑(WithVal.toVal (w.valuation L) (algebraMap K L x))
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

theorem completionMap_injective : Function.Injective (completionMap v w) :=
  (completionMap v w).injective

/-- Use only locally to avoid conflicting choices when K=L. -/
@[instance_reducible] def completionAlgebra : Algebra Kv Lw := (completionMap v w).toAlgebra

local instance : Algebra Kv Lw := completionAlgebra v w

local instance : IsScalarTower K Kv Lw := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change algebraMap K Lw x = completionMap v w (algebraMap K Kv x)
  rw [completionMap_algebraMap, IsScalarTower.algebraMap_apply K L Lw]

local instance : ContinuousSMul Kv Lw where
  continuous_smul := by
    change Continuous (fun x : Kv × Lw => completionMap v w x.1 * x.2)
    exact ((continuous_completionMap v w).comp continuous_fst).mul continuous_snd

/-- Finite extension of actual complete fields, not a finiteness assumption. -/
theorem completion_finite : Module.Finite Kv Lw := inferInstance

theorem completion_finrank_pos : 0 < Module.finrank Kv Lw := by
  letI := completion_finite v w
  exact Module.finrank_pos

/-- Compatibility of the two Mathlib ramification-index conventions for
the actual height-one primes of the number-field extension. -/
theorem completion_ramification_index_eq :
    v.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 K) := by
  letI : w.asIdeal.IsPrime := w.isPrime
  exact Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot

/-- On embedded global elements the valuations differ by the ramification power. -/
theorem completion_value_global (x : K) :
    (Valued.v : Valuation Lw ℤᵐ⁰) (completionMap v w (algebraMap K Kv x)) =
      ((Valued.v : Valuation Kv ℤᵐ⁰) (algebraMap K Kv x)) ^
        v.asIdeal.ramificationIdx' w.asIdeal := by
  rw [completionMap_algebraMap]
  change (Valued.v : Valuation Lw ℤᵐ⁰) ((algebraMap K L x : L) : Lw) =
    ((Valued.v : Valuation Kv ℤᵐ⁰) (x : Kv)) ^ v.asIdeal.ramificationIdx' w.asIdeal
  rw [HeightOneSpectrum.adicCompletion.valued_coe,
    HeightOneSpectrum.adicCompletion.valued_coe]
  rw [completion_ramification_index_eq v w]
  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm

/-- Normalizing by p cancels the ramification factor on global elements. -/
theorem normalized_order_global (p : ℕ) (x : K)
    (hp : WithZero.log ((Valued.v : Valuation Kv ℤᵐ⁰)
      (algebraMap K Kv (p : K))) ≠ 0) :
    Module23.normalizedOrder
      ((Valued.v : Valuation Lw ℤᵐ⁰) (completionMap v w (algebraMap K Kv (p : K))))
      ((Valued.v : Valuation Lw ℤᵐ⁰) (completionMap v w (algebraMap K Kv x))) =
    Module23.normalizedOrder
      ((Valued.v : Valuation Kv ℤᵐ⁰) (algebraMap K Kv (p : K)))
      ((Valued.v : Valuation Kv ℤᵐ⁰) (algebraMap K Kv x)) := by
  rw [completion_value_global, completion_value_global]
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have he' : (v.asIdeal.ramificationIdx' w.asIdeal : ℚ) ≠ 0 := by exact_mod_cast he
  have hp' : ((WithZero.log ((Valued.v : Valuation Kv ℤᵐ⁰)
      (algebraMap K Kv (p : K))) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hp
  unfold Module23.normalizedOrder
  simp only [WithZero.log_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  field_simp [he', hp']

end Completion

section Scale
variable {K : Type*} [Field K] [NumberField K]
variable (N : ℕ) (s : Bool) (z d : K) (p : ℕ) [Fact (Nat.Prime p)]
local notation "L" => Module32.ScaleField N s z d
local notation "w" => Module32.primeAbove L p

/-- Use the restriction of the actual chosen scale prime, not a separately chosen prime. -/
def scaleBasePrime : HeightOneSpectrum (𝓞 K) := restrictedPrime (K := K) w

instance scaleBasePrime_liesOver :
    (w).asIdeal.LiesOver (scaleBasePrime N s z d p).asIdeal :=
  restrictedPrime_liesOver w

theorem scaleBasePrime_above :
    (scaleBasePrime N s z d p).asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  letI := Module32.primeAbove_liesOver L p
  exact restrictedPrime_above p w

abbrev ScaleBaseCompletion := (scaleBasePrime N s z d p).adicCompletion K

def scaleLocalEmbedding :
    ScaleBaseCompletion N s z d p →+* Module32.ScaleCompletion N s z d p :=
  completionMap (scaleBasePrime N s z d p) w

theorem scaleLocalEmbedding_commutes (x : K) :
    scaleLocalEmbedding N s z d p (algebraMap K (ScaleBaseCompletion N s z d p) x) =
      Module32.scaleEmbedding N s z d p x :=
  completionMap_algebraMap (scaleBasePrime N s z d p) w x

theorem scaleLocalEmbedding_injective : Function.Injective (scaleLocalEmbedding N s z d p) :=
  (scaleLocalEmbedding N s z d p).injective

@[instance_reducible] def scaleLocalAlgebra :
    Algebra (ScaleBaseCompletion N s z d p) (Module32.ScaleCompletion N s z d p) :=
  completionAlgebra (scaleBasePrime N s z d p) w

theorem scaleLocal_finite :
    letI := scaleLocalAlgebra N s z d p
    Module.Finite (ScaleBaseCompletion N s z d p) (Module32.ScaleCompletion N s z d p) :=
  completion_finite (scaleBasePrime N s z d p) w

end Scale
end
end PaperIIClean.Module33
