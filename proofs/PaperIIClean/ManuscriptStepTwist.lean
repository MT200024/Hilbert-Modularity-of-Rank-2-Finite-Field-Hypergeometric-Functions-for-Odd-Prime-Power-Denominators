import PaperIIClean.FrobeniusPower
import PaperIIClean.ActualAutomorphicSystemComparison

/-! The quadratic ambiguity in the twisted comparison cancels over
any even residue degree. The formula also tracks its sign at odd degree. -/
namespace PaperIIClean.Manuscript.AutomorphicTwist
variable {E : Type*} [Field E]

theorem quadratic_twist_power_traces
    (α β γ δ a d ε : E) (he : ε^2 = 1)
    (hs : α + β = a) (hd : α*β = d)
    (ht : γ + δ = ε*a) (hm : γ*δ = d) :
    (∀ n : ℕ, γ^n + δ^n = ε^n * (α^n + β^n)) ∧
    (∀ n : ℕ, γ^(2*n) + δ^(2*n) = α^(2*n) + β^(2*n)) ∧
    γ^2 + δ^2 = a^2 - 2*d := by
  have hsum : ε*α + ε*β = ε*a := by rw [← mul_add, hs]
  have hprod : ε*α*(ε*β) = d := by
    rw [show ε*α*(ε*β) = ε^2*(α*β) by ring, he, one_mul, hd]
  have h (n : ℕ) : γ^n + δ^n = ε^n * (α^n + β^n) := by
    rw [common_quadratic_all_power_traces γ δ (ε*α) (ε*β) (ε*a) d ht hsum hm hprod n,
      mul_pow, mul_pow, mul_add]
  refine ⟨h,?_,?_⟩
  · intro n
    rw [h, pow_mul ε 2 n, he, one_pow, one_mul]
  · rw [h, he, one_mul, trace_square α β a d hs hd]

end PaperIIClean.Manuscript.AutomorphicTwist
