import PaperIIClean.RealCyclotomicDegree
import PaperIIClean.CyclotomicPrimeRamification
import PaperIIClean.LocalCyclotomicCompletion
import Mathlib.RingTheory.RamificationInertia.Basic

/-! Descent of the unique prime in a totally ramified cyclotomic field.
This establishes ideal-theoretic facts in the actual symmetric-sum
subfield. The comparison of the completion dimension with the
ramification index is a separate obligation. -/
namespace PaperIIClean.Module45
open NumberField Ideal IsDedekindDomain
noncomputable section

section Descent
variable (p : ℕ) [Fact (Nat.Prime p)]
variable (K F : Type*) [Field K] [Field F] [NumberField K] [NumberField F]
variable [Algebra K F]
local notation "P" => (Ideal.span ({(p : ℤ)} : Set ℤ))
local notation "v" => (Module32.primeAbove K p)

/-- Any prime of the subfield lifts to a prime of the larger field.
If the latter has only one prime over p, so does the subfield. -/
theorem unique_prime_descends
    (hF : (Ideal.primesOver P (𝓞 F)).ncard = 1) :
    (Ideal.primesOver P (𝓞 K)).ncard = 1 := by
  classical
  letI := Module32.primeAbove_liesOver K p
  obtain ⟨W,hW⟩ := Set.ncard_eq_one.mp hF
  have lift_eq (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver P] :
      Q = W.under (𝓞 K) := by
    obtain ⟨⟨U,hU,hUQ⟩⟩ :=
      (inferInstance : Nonempty ↑(Ideal.primesOver Q (𝓞 F)))
    letI : U.IsPrime := hU
    letI : U.LiesOver Q := hUQ
    letI : U.LiesOver P := Ideal.LiesOver.trans U Q P
    have hm : U ∈ Ideal.primesOver P (𝓞 F) := ⟨hU,inferInstance⟩
    rw [hW, Set.mem_singleton_iff] at hm
    rw [U.over_def Q, hm]
  letI : (v).asIdeal.IsPrime := (v).isPrime
  have hv := lift_eq (v).asIdeal
  apply Set.ncard_eq_one.mpr
  refine ⟨(v).asIdeal,?_⟩
  ext Q
  constructor
  · intro hQ
    letI : Q.IsPrime := hQ.1
    letI : Q.LiesOver P := hQ.2
    exact Set.mem_singleton_iff.mpr ((lift_eq Q).trans hv.symm)
  · intro hQ
    rw [Set.mem_singleton_iff] at hQ
    subst Q
    exact ⟨inferInstance,inferInstance⟩

/-- Residue degree one descends along the same tower. -/
theorem inertia_one_descends
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver P]
    (hF : ∀ W : Ideal (𝓞 F), W.IsPrime → W.LiesOver P → W.inertiaDeg ℤ = 1) :
    Q.inertiaDeg ℤ = 1 := by
  obtain ⟨⟨W,hW,hWQ⟩⟩ :=
    (inferInstance : Nonempty ↑(Ideal.primesOver Q (𝓞 F)))
  letI : W.IsPrime := hW
  letI : W.LiesOver Q := hWQ
  letI : W.LiesOver P := Ideal.LiesOver.trans W Q P
  have h := Ideal.inertiaDeg_tower (R := ℤ) Q W
  rw [hF W hW inferInstance] at h
  exact Nat.eq_one_of_mul_eq_one_left h.symm

end Descent

section Degree
variable (p : ℕ) [Fact (Nat.Prime p)]
variable (K : Type*) [Field K] [NumberField K]
local notation "P" => (Ideal.span ({(p : ℤ)} : Set ℤ))

/-- The global ramification-inertia formula gives total ramification
when there is a unique prime and its residue degree is one. -/
theorem unique_prime_ramification
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver P]
    (hcard : (Ideal.primesOver P (𝓞 K)).ncard = 1)
    (hf : Q.inertiaDeg ℤ = 1) :
    Q.ramificationIdx ℤ = Module.finrank ℚ K := by
  classical
  have hp : Prime (p : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : Nat.Prime p))
  letI : Ideal.IsPrime P := Ideal.isPrime_span_singleton_of_prime hp
  obtain ⟨T,hT⟩ := Set.ncard_eq_one.mp hcard
  have hQ : Q ∈ Ideal.primesOver P (𝓞 K) := ⟨inferInstance,inferInstance⟩
  let q : Ideal.primesOver P (𝓞 K) := ⟨Q,hQ⟩
  letI : Unique (Ideal.primesOver P (𝓞 K)) :=
    ⟨q,fun x => Subtype.ext (by
      have hx := x.property
      rw [hT,Set.mem_singleton_iff] at hx
      have hq := hQ
      rw [hT,Set.mem_singleton_iff] at hq
      exact hx.trans hq.symm)⟩
  letI : Fintype (Ideal.primesOver P (𝓞 K)) := Fintype.ofFinite _
  have h := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
  rw [Finset.sum_unique] at h
  change Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = Module.finrank ℤ (𝓞 K) at h
  rw [hf,mul_one,NumberField.RingOfIntegers.rank] at h
  exact h

end Degree

section Real
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p^(a+1)} ℚ F]
local instance : NeZero (p^(a+1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
local notation "K" => (Module44.realCyclotomicField (p^(a+1)) F)
local notation "P" => (Ideal.span ({(p : ℤ)} : Set ℤ))

/-- The actual symmetric-sum subfield has exactly one prime over p. -/
theorem real_unique_prime :
    (Ideal.primesOver P (𝓞 K)).ncard = 1 :=
  unique_prime_descends p K F (Module40.cyclotomic_unique_prime p a F)

/-- Its residue degree is one. -/
theorem real_inertia_one (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver P] :
    Q.inertiaDeg ℤ = 1 := by
  apply inertia_one_descends p K F Q
  intro W hW hWP
  letI := hW
  letI := hWP
  exact Module40.cyclotomic_inertia_one p a F W

/-- The real-cyclotomic ramification index is exactly half the totient. -/
theorem real_ramification_exact (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver P]
    (hN : 2 < p^(a+1)) :
    Q.ramificationIdx ℤ = (p^(a+1)).totient / 2 := by
  rw [unique_prime_ramification p K Q (real_unique_prime p a F)
    (real_inertia_one p a F Q)]
  exact Module44.real_global_degree (p^(a+1)) F hN

end Real
end
end PaperIIClean.Module45
