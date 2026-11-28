import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic

namespace PaperIIClean.Step9

/-- An integer multiple with multiplier at least two cannot equal one. -/
theorem integer_obstruction (p : ℕ) (hp : 2 ≤ p) (v : ℤ) :
    (p : ℤ) * v ≠ 1 := by
  intro h
  have hp' : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  by_cases hv : v ≤ 0
  · have hh := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ (p : ℤ) by omega) hv
    omega
  · have hv' : 1 ≤ v := by omega
    have hh := mul_le_mul_of_nonneg_left hv' (show (0 : ℤ) ≤ (p : ℤ) by omega)
    simp only [mul_one] at hh
    omega

/-- The discrete valuation obstruction, in Mathlib's multiplicative convention. -/
theorem nonpower_of_value {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (f : K) (hf : v f = WithZero.exp (-1 : ℤ))
    (p : ℕ) (hp : 2 ≤ p) (g : K) : g ^ p ≠ f := by
  intro h
  have hh : (v g) ^ p = WithZero.exp (-1 : ℤ) := by
    calc
      (v g) ^ p = v (g ^ p) := (v.map_pow g p).symm
      _ = v f := congrArg (fun t : K => v t) h
      _ = WithZero.exp (-1 : ℤ) := hf
  have hlog : (p : ℤ) * WithZero.log (v g) = -1 := by
    have h' : WithZero.log ((v g) ^ p) =
        WithZero.log (WithZero.exp (-1 : ℤ)) :=
      congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) hh
    rw [WithZero.log_pow, WithZero.log_exp] at h'
    simpa only [nsmul_eq_mul] using h'
  apply integer_obstruction p hp (- WithZero.log (v g))
  calc
    (p : ℤ) * (- WithZero.log (v g)) = -((p : ℤ) * WithZero.log (v g)) := mul_neg _ _
    _ = 1 := by simp only [hlog, neg_neg]

/-- The X-adic valuation of the rational-function indeterminate. -/
theorem x_value (K : Type*) [Field K] :
    RatFunc.polynomialValuationX K (RatFunc.X : RatFunc K) =
      WithZero.exp (-1 : ℤ) := by
  exact Polynomial.valuation_X_eq_neg_one K

/-- The Euler rational function has X-adic valuation exp(-1). -/
theorem euler_value (K : Type*) [Field K] (xi : K) :
    RatFunc.polynomialValuationX K
      (RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) / (1 - RatFunc.X)) =
      WithZero.exp (-1 : ℤ) := by
  let v := RatFunc.polynomialValuationX K
  change v (RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) / (1 - RatFunc.X)) = _
  have hx : v RatFunc.X = WithZero.exp (-1 : ℤ) := x_value K

  have hlt : v RatFunc.X < 1 := by
    rw [hx]
    rw [WithZero.exp_lt_one_iff]
    decide
  have hc : v (RatFunc.C xi) ≤ 1 := by
    change v (algebraMap K (RatFunc K) xi) ≤ 1
    first | exact Valuation.IsTrivialOn.valuation_algebraMap_le_one v xi | exact?
  have hcx : v (RatFunc.C xi * RatFunc.X) < v 1 := by
    rw [map_mul, map_one]
    calc
      v (RatFunc.C xi) * v RatFunc.X ≤ 1 * v RatFunc.X := by gcongr
      _ = v RatFunc.X := one_mul _
      _ < 1 := hlt
  have hnum : v (1 - RatFunc.C xi * RatFunc.X) = 1 := by
    rw [v.map_sub_eq_of_lt_left hcx, map_one]
  have hden : v (1 - RatFunc.X) = 1 := by
    have h : v RatFunc.X < v 1 := by simpa using hlt
    rw [v.map_sub_eq_of_lt_left h, map_one]
  calc
    v (RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) / (1 - RatFunc.X)) =
        v (RatFunc.X * (1 - RatFunc.C xi * RatFunc.X)) / v (1 - RatFunc.X) :=
      v.map_div _ _
    _ = (v RatFunc.X * v (1 - RatFunc.C xi * RatFunc.X)) / v (1 - RatFunc.X) := by
      rw [v.map_mul]
    _ = WithZero.exp (-1 : ℤ) := by
      rw [hx, hnum, hden, mul_one, div_one]

/-- The non-power condition required by the Euler Kummer criterion. -/
theorem euler_nonpower (K : Type*) [Field K] (xi : K)
    (p : ℕ) (hp : 2 ≤ p) (g : RatFunc K) :
    g ^ p ≠ RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) / (1 - RatFunc.X) := by
  exact nonpower_of_value (RatFunc.polynomialValuationX K) _ (euler_value K xi) p hp g

end PaperIIClean.Step9

#print axioms PaperIIClean.Step9.integer_obstruction
#print axioms PaperIIClean.Step9.nonpower_of_value
#print axioms PaperIIClean.Step9.x_value
#print axioms PaperIIClean.Step9.euler_value
#print axioms PaperIIClean.Step9.euler_nonpower
