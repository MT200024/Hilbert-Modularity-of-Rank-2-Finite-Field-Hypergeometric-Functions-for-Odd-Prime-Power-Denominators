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


/-! A common characteristic polynomial determines every power
trace, including the split and inert residue-degree cases.
This compares eigenvalue pairs; existence of the automorphic
representation and the geometric Frobenius comparison remain inputs. -/
namespace PaperIIClean
variable {R : Type*} [CommRing R]

theorem common_quadratic_all_power_traces
    (alpha beta gamma delta a d : R)
    (hab : alpha + beta = a) (hcd : gamma + delta = a)
    (hprod1 : alpha*beta = d) (hprod2 : gamma*delta = d) :
    ∀ n : ℕ, alpha^n+beta^n = gamma^n+delta^n := by
  have h : ∀ n : ℕ,
      (alpha^n+beta^n = gamma^n+delta^n) ∧
      (alpha^(n+1)+beta^(n+1) = gamma^(n+1)+delta^(n+1)) := by
    intro n
    induction n with
    | zero => exact ⟨by simp, by simpa using hab.trans hcd.symm⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      change alpha^(n+2)+beta^(n+2) = gamma^(n+2)+delta^(n+2)
      rw [rank_two_power_trace_recurrence alpha beta a d hab hprod1 n,
        rank_two_power_trace_recurrence gamma delta a d hcd hprod2 n,ih.1,ih.2]
  exact fun n => (h n).1

theorem quadratic_twist_all_power_traces
    (alpha beta s : R) (hs : s*s = 1) (n : ℕ) :
    (s*alpha)^n+(s*beta)^n = s^n*(alpha^n+beta^n) := by
  rw [mul_pow,mul_pow,mul_add]

end PaperIIClean
#print axioms PaperIIClean.common_quadratic_all_power_traces
#print axioms PaperIIClean.quadratic_twist_all_power_traces
