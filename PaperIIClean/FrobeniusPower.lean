import Mathlib.Tactic.Ring

/-!
Algebraic Frobenius power traces. These are **only** the commutative-ring
identities used at the last step of `thm:intro-finitefield`.
They do NOT construct the Galois representation or prove modularity.
-/
namespace PaperIIClean

variable {R : Type*} [CommRing R]

/-- Two eigenvalues of trace `a` and product `n` satisfy the inert-degree-two formula. -/
theorem trace_square (α β a n : R)
    (htrace : α + β = a) (hdet : α * β = n) :
    α ^ 2 + β ^ 2 = a ^ 2 - 2 * n := by
  rw [← htrace, ← hdet]
  ring

/-- Trace of the zeroth Frobenius power in dimension two. -/
theorem rank_two_power_trace_zero (α β : R) :
    α ^ 0 + β ^ 0 = 2 := by
  simpa only [pow_zero] using (one_add_one_eq_two : (1 : R) + 1 = 2)

/-- Universal trace recurrence determined by trace and determinant. -/
theorem rank_two_power_trace_recurrence
    (α β a n : R) (htrace : α + β = a) (hdet : α * β = n)
    (k : ℕ) :
    α ^ (k + 2) + β ^ (k + 2) =
      a * (α ^ (k + 1) + β ^ (k + 1)) -
      n * (α ^ k + β ^ k) := by
  rw [← htrace, ← hdet]
  simp only [pow_add, pow_one, pow_two]
  ring

end PaperIIClean
