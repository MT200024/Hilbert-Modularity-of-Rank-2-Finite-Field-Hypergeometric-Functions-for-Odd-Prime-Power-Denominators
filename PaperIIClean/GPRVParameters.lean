import PaperIIClean.Parameters

/-!
# Paper II — elementary identities for shifted GPRV parameters
These identities are ingredients of `lem:GPRV-applicability`.
They DO NOT establish GPRV genericity, (Irr), or its stabilizer.
-/

namespace PaperIIClean

/-- The shifted upper parameters `m/N` and `-m/N` sum to zero. -/
theorem shifted_upper_sum (m N : ℚ) :
    m / N + (-m / N) = 0 := by
  ring

/-- The symmetric hypergeometric upper parameters sum to one. -/
theorem symmetric_upper_sum (m N : ℚ) :
    m / N + (1 - m / N) = 1 := by
  ring

/-- The shifted lower parameters `(0,0)` sum to zero. -/
theorem shifted_lower_sum : (0 : ℚ) + 0 = 0 := by
  ring

end PaperIIClean
