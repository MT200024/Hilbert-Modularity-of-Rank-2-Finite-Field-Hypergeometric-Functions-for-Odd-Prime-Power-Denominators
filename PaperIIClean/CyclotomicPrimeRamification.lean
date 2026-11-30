import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.Tactic

/-! Exact ideal-theoretic cyclotomic facts in the manuscript's
lem:cyclotomic-local-facts. We use Mathlib's already formalized ramification
and inertia formulas rather than supplying these as hypotheses.
The real-subfield completion degree is not asserted in this file. -/
namespace PaperIIClean.Module40
open NumberField Ideal
noncomputable section

section PrimePower
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p^(a+1)} ℚ F]

include a in
theorem cyclotomic_unique_prime :
    (Ideal.primesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) (𝓞 F)).ncard = 1 :=
  IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow p a F

variable (P : Ideal (𝓞 F)) [P.IsPrime]
variable [P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]

include p a in
theorem cyclotomic_inertia_one : P.inertiaDeg ℤ = 1 :=
  IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime_pow p a F P

theorem cyclotomic_ramification_exact :
    P.ramificationIdx ℤ = p^a*(p-1) :=
  IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow p a F P

theorem cyclotomic_ramification_totient :
    P.ramificationIdx ℤ = (p^(a+1)).totient := by
  rw [cyclotomic_ramification_exact p a F P, Nat.totient_prime_pow_succ (Fact.out : Nat.Prime p)]

end PrimePower

section Away
variable (n q : ℕ) [Fact (Nat.Prime q)] [NeZero n]
variable (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]
variable (P : Ideal (𝓞 F)) [P.IsPrime]
variable [P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))]

theorem cyclotomic_unramified_away (hq : ¬ q ∣ n) :
    P.ramificationIdx ℤ = 1 :=
  IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m := n) q F P hq

theorem cyclotomic_residue_degree_away (hq : ¬ q ∣ n) :
    P.inertiaDeg ℤ = orderOf (q : ZMod n) :=
  IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := n) q F P hq

end Away
end
end PaperIIClean.Module40

/-! Manuscript local-facts residue statement at the actual prime
ideal quotient, with the exact residue cardinality. -/
namespace PaperIIClean.Manuscript.CyclotomicLocalFacts
open NumberField Ideal
noncomputable section
variable (n q : ℕ) [NeZero n] [Fact (Nat.Prime q)]
variable (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]
variable (P : Ideal (𝓞 F)) [P.IsMaximal]
variable [P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))]

theorem away_prime_ramification_and_reduction
    (hq : ¬ q ∣ n) :
    P.ramificationIdx ℤ = 1 ∧
    IsPrimitiveRoot
      (Ideal.Quotient.mk P (IsCyclotomicExtension.zeta_spec n ℚ F).toInteger) n ∧
    n ∣ Nat.card (𝓞 F ⧸ P) - 1 := by
  classical
  letI := Ideal.Quotient.field P
  letI := Fintype.ofFinite (𝓞 F ⧸ P)
  have hc : Nat.Coprime q n :=
    (Fact.out : Nat.Prime q).coprime_iff_not_dvd.mpr hq
  have hz := IsCyclotomicExtension.zeta_spec n ℚ F
  have hr : IsPrimitiveRoot (Ideal.Quotient.mk P hz.toInteger) n := by
    refine hz.toInteger_isPrimitiveRoot.idealQuotient_mk
      (by simpa using IsMaximal.ne_top (inferInstance : P.IsMaximal)) ?_
    rw [← pow_inertiaDeg q]
    exact Nat.Coprime.pow_left _ hc
  have hd := (hr.pow_eq_one_iff_dvd _).mp
    (FiniteField.pow_card_sub_one_eq_one _ (hr.ne_zero (NeZero.ne n)))
  refine ⟨Module40.cyclotomic_unramified_away n q F P hq,hr,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact hd

end
end PaperIIClean.Manuscript.CyclotomicLocalFacts
#print axioms PaperIIClean.Manuscript.CyclotomicLocalFacts.away_prime_ramification_and_reduction


/-! The finite decomposition group in lem:ratio-field. The actual
prime of the full cyclotomic number field is fixed by every global
automorphism, hence also by the relative quadratic subgroup.
Surjectivity from an absolute decomposition group is a separate
local-to-global Galois comparison. -/
namespace PaperIIClean.Manuscript.RatioField
open NumberField Ideal
noncomputable section
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p^(a+1)} ℚ F]

include a in
theorem prime_power_finite_decomposition_full
    (P : Ideal.primesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) (𝓞 F)) :
    ∀ sigma : F ≃ₐ[ℚ] F, sigma • P = P := by
  classical
  obtain ⟨Q,hQ⟩ := Set.ncard_eq_one.mp (Module40.cyclotomic_unique_prime p a F)
  intro sigma
  have unique (I : Ideal (𝓞 F))
      (hI : I ∈ Ideal.primesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) (𝓞 F)) :
      I = Q := Set.mem_singleton_iff.mp (hQ ▸ hI)
  exact Subtype.ext ((unique _ (sigma • P).property).trans (unique _ P.property).symm)

include a in
/-- No additional restriction on the finite Galois automorphism is
imposed by the decomposition condition at the unique prime. -/
theorem prime_power_finite_stabilizer_top
    (P : Ideal.primesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) (𝓞 F)) :
    MulAction.stabilizer (F ≃ₐ[ℚ] F) P = ⊤ := by
  apply top_unique
  intro sigma _
  exact prime_power_finite_decomposition_full p a F P sigma

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.prime_power_finite_decomposition_full
#print axioms PaperIIClean.Manuscript.RatioField.prime_power_finite_stabilizer_top
