import PaperIIClean.Parameters

/-!
# Paper II — basic numerical checks
These are arithmetic checks, NOT proofs of any main modularity statement.
-/

namespace PaperIIClean

/-- Threshold for the `N=25` prime-five, exponent-two example. -/
theorem threshold_twentyfive : 2 * (2 : ℤ) + 1 = 5 := by
  norm_num

/-- Threshold for the `N=9` ternary, exponent-two example. -/
theorem threshold_nine : 2 * (2 : ℤ) + 2 = 6 := by
  norm_num

/-- The integer appearing in the `N=9` power calculation. -/
theorem nine_power_calculation : (3 : ℕ) ^ 6 = 729 := by
  norm_num

/-- The integer appearing in the `N=25` power calculation. -/
theorem twentyfive_power_calculation : (5 : ℕ) ^ 5 = 3125 := by
  norm_num

end PaperIIClean
