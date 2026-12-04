import PaperIIClean.LocalCyclotomicCompletion
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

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
      (Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hmem)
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


/-! Embed the actual finite completion into the prescribed algebraic
closure of the p-adic field. This uses the previously proved finite
embedding, not an assumed algebraic extension. The comparison of the
chosen valuation with a prescribed closure valuation is separate. -/
namespace PaperIIClean.Module38
open NumberField IsDedekindDomain
noncomputable section
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
variable {K : Type*} [Field K] [NumberField K]
variable (w : HeightOneSpectrum (𝓞 K)) (p : Nat.Primes)
variable [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]

/-- The completed number field embeds over Q_p into its algebraic closure. -/
theorem completion_embeds_in_padic_closure :
    letI := (padicEmbedding w p).toAlgebra
    Nonempty (w.adicCompletion K →ₐ[ℚ_[p.1]] AlgebraicClosure ℚ_[p.1]) := by
  letI := (padicEmbedding w p).toAlgebra
  letI : Module.Finite ℚ_[p.1] (w.adicCompletion K) := padicEmbedding_finite w p
  letI : Algebra.IsAlgebraic ℚ_[p.1] (w.adicCompletion K) := Algebra.IsAlgebraic.of_finite _ _
  exact ⟨IsAlgClosed.lift⟩

/-- The embedding commutes with the actual previously constructed
p-adic inclusion, rather than just an unspecified field embedding. -/
theorem completion_ring_embedding_in_padic_closure :
    ∃ g : w.adicCompletion K →+* AlgebraicClosure ℚ_[p.1],
      Function.Injective g ∧
      ∀ t : ℚ_[p.1], g (padicEmbedding w p t) =
        algebraMap ℚ_[p.1] (AlgebraicClosure ℚ_[p.1]) t := by
  letI := (padicEmbedding w p).toAlgebra
  obtain ⟨g⟩ := completion_embeds_in_padic_closure w p
  exact ⟨g.toRingHom,g.injective,fun t => g.commutes t⟩

end
end PaperIIClean.Module38
#print axioms PaperIIClean.Module38.completion_embeds_in_padic_closure
#print axioms PaperIIClean.Module38.completion_ring_embedding_in_padic_closure
