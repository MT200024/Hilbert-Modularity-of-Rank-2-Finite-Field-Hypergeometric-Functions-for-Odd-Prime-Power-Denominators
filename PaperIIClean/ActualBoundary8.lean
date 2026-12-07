import PaperIIClean.Correspondence8
import Mathlib.RingTheory.Kaehler.Basic

/-! The zero differential used in the proof of Lemma 2.7 is proved
on genuine derivations, hence on the universal Kaehler derivation
of affine coordinate algebras. This does not yet prove intersection
multiplicity one or construct the etale cohomology comparison. -/
namespace PaperIIClean.Manuscript.FrobeniusConvention
section Differential
variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

theorem derivation_of_power_zero (D : Derivation R A M)
    (n : ℕ) (hn : (n : A) = 0) (x : A) :
    D (x^n) = 0 := by
  rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, hn, zero_smul]

theorem derivation_of_prime_power_zero (D : Derivation R A M)
    (p : ℕ) [CharP A p] (j : ℕ) (hj : j ≠ 0) (x : A) :
    D (x^(p^j)) = 0 := by
  apply derivation_of_power_zero
  rw [Nat.cast_pow, CharP.cast_eq_zero A p, zero_pow hj]

end Differential

/-- On every affine coordinate algebra of characteristic p, the
p^j-power map kills the universal differential for j > 0. -/
theorem kaehler_frobenius_zero (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (p : ℕ) [CharP A p]
    (j : ℕ) (hj : j ≠ 0) (x : A) :
    KaehlerDifferential.D R A (x^(p^j)) = 0 := by
  exact derivation_of_prime_power_zero (KaehlerDifferential.D R A) p j hj x

end PaperIIClean.Manuscript.FrobeniusConvention
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.derivation_of_power_zero
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.derivation_of_prime_power_zero
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.kaehler_frobenius_zero
