import PaperIIClean.TraceComparison8
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Actual affine Frobenius fixed locus: impose the equations
x^n-x for every element of the coordinate algebra. Its universal
relative differentials vanish when n is zero in the base.
This does not supply the proper curve intersection theorem or etale
cohomology / smooth proper base change. -/
namespace PaperIIClean.Manuscript.FrobeniusConvention
noncomputable section
variable (A : Type*) [CommRing A]

def fixedPowerIdeal (n : ℕ) : Ideal A :=
  Ideal.span (Set.range (fun x : A => x^n-x))

theorem fixedPower_quotient (n : ℕ) (y : A ⧸ fixedPowerIdeal A n) :
    y^n = y := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hm : x^n-x ∈ fixedPowerIdeal A n :=
    Ideal.subset_span ⟨x,rfl⟩
  have hz := (Ideal.Quotient.eq_zero_iff_mem).mpr hm
  rw [map_sub,map_pow] at hz
  exact sub_eq_zero.mp hz

theorem fixedPower_differential_zero (R : Type*) [CommRing R] [Algebra R A]
    (n : ℕ) (hn : (n : A) = 0)
    (y : A ⧸ fixedPowerIdeal A n) :
    KaehlerDifferential.D R (A ⧸ fixedPowerIdeal A n) y = 0 := by
  have hn' : (n : A ⧸ fixedPowerIdeal A n) = 0 := by
    simpa only [map_natCast,map_zero] using
      congrArg (Ideal.Quotient.mk (fixedPowerIdeal A n)) hn
  have hd := derivation_of_power_zero
    (KaehlerDifferential.D R (A ⧸ fixedPowerIdeal A n)) n hn' y
  rw [fixedPower_quotient A n y] at hd
  exact hd

end
end PaperIIClean.Manuscript.FrobeniusConvention
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.fixedPower_quotient
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.fixedPower_differential_zero
