import PaperIIClean.GPRVNonPower
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace PaperIIClean.Step10

/-- The Euler Kummer polynomial is irreducible over the rational function field
for every odd prime power of positive exponent. -/
theorem eulerKummer_irreducible (K : Type*) [Field K] (xi : K)
    (p a : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (ha : a ≠ 0) :
    Irreducible
      ((Polynomial.X : Polynomial (RatFunc K)) ^ (p ^ a) -
        Polynomial.C (RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) /
          (1 - RatFunc.X))) := by
  have hnon : ∀ g : RatFunc K,
      g ^ p ≠ RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) /
        (1 - RatFunc.X) :=
    PaperIIClean.Step9.euler_nonpower K xi p hp.two_le
  first
  | exact (irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two hp hp2 ha).2 hnon
  | exact (X_pow_sub_C_irreducible_iff_of_prime_pow_of_ne_two hp hp2 ha).2 hnon

/-- The same polynomial is irreducible after extending the constant field
 to an algebraic closure. The polynomial variable is distinct from RatFunc.X. -/
theorem eulerKummer_irreducible_over_algClosure (K : Type*) [Field K]
    (xi : K) (p a : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (ha : a ≠ 0) :
    Irreducible
      ((Polynomial.X : Polynomial (RatFunc (AlgebraicClosure K))) ^ (p ^ a) -
        Polynomial.C (RatFunc.X *
          (1 - RatFunc.C (algebraMap K (AlgebraicClosure K) xi) * RatFunc.X) /
          (1 - RatFunc.X))) := by
  exact eulerKummer_irreducible (AlgebraicClosure K)
    (algebraMap K (AlgebraicClosure K) xi) p a hp hp2 ha

end PaperIIClean.Step10

#print axioms PaperIIClean.Step10.eulerKummer_irreducible
#print axioms PaperIIClean.Step10.eulerKummer_irreducible_over_algClosure
