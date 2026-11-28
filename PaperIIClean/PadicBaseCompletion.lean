import PaperIIClean.LocalCyclotomicCompletion
import Mathlib.RingTheory.Finiteness.Basic

/-! Identify the rational base of the local extension with the usual
p-adic field. This uses the actual prime below a chosen number-field place.
It does not yet calculate the degree of the real cyclotomic completion. -/
namespace PaperIIClean.Module38
open NumberField IsDedekindDomain
noncomputable section

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

section Rational
variable (v : HeightOneSpectrum (𝓞 ℚ)) (p : Nat.Primes)
variable [v.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]

/-- A place above (p) has p as its prime index. -/
theorem rational_prime_index : Rat.HeightOneSpectrum.primesEquiv v = p := by
  have hmem : (p.1 : 𝓞 ℚ) ∈ v.asIdeal := by
    have h := (Ideal.mem_of_liesOver v.asIdeal
      (Ideal.span ({(p.1 : ℤ)} : Set ℤ)) (p.1 : ℤ)).1
      (Ideal.subset_span (by simp))
    simpa only [map_natCast] using h
  have hm : (p.1 : ℤ) ∈ v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
    simpa only [map_natCast] using
      (Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).toRingHom hmem)
  have hd := (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).2 hm
  apply Subtype.ext
  change Rat.HeightOneSpectrum.natGenerator v = p.1
  exact ((Nat.dvd_prime p.2).mp hd).resolve_left
    (Rat.HeightOneSpectrum.prime_natGenerator v).ne_one

/-- The ordinary p-adic field is the completion at the restricted rational place. -/
def rationalCompletionEquiv : ℚ_[p.1] ≃A[ℚ] v.adicCompletion ℚ := by
  rw [← rational_prime_index v p]
  exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm

end Rational

section NumberField
variable {K : Type*} [Field K] [NumberField K]
variable (w : HeightOneSpectrum (𝓞 K)) (p : Nat.Primes)
variable [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
local notation "v" => Module33.restrictedPrime (K := ℚ) w

local instance : (v).asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ)) :=
  Module33.restrictedPrime_above p.1 w

/-- Compose the standard p-adic equivalence with the proved completion map. -/
def padicEmbedding : ℚ_[p.1] →+* w.adicCompletion K :=
  (Module33.completionMap v w).comp (rationalCompletionEquiv v p).toAlgEquiv.toRingHom

theorem padicEmbedding_injective : Function.Injective (padicEmbedding w p) :=
  (padicEmbedding w p).injective

/-- The completed number field is an actual finite extension of Q_p. -/
theorem padicEmbedding_finite : (padicEmbedding w p).Finite := by
  have hf : (Module33.completionMap v w).Finite := Module33.completion_finite v w
  have hg : (rationalCompletionEquiv v p).toAlgEquiv.toRingHom.Finite :=
    RingHom.Finite.of_surjective _ (rationalCompletionEquiv v p).surjective
  exact hf.comp hg

end NumberField
end
end PaperIIClean.Module38
