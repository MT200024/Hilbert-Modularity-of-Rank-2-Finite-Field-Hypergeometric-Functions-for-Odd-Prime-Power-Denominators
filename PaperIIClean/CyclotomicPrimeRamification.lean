import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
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
