import PaperIIClean.SevenDirichlet19

/-! #19: the algebraic Hecke character condition need only hold on
the squares of units (totally positive units in the totally real
case). Remove that finite-index restriction before applying the
actual Dirichlet theorem. Global reciprocity, local algebraicity
of a de Rham line and its norm-power Frobenius formula remain cited
inputs; no Galois character classification is declared as an axiom. -/
namespace PaperIIClean.Manuscript.PurityObstruction
open NumberField NumberField.Units NumberField.InfinitePlace
open scoped BigOperators
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

theorem parallel_exponents_from_unit_squares
    (n : InfinitePlace K → ℤ)
    (horth : ∀ x : (𝓞 K)ˣ,
      ∑ w : InfinitePlace K, (n w : ℝ) *
        (w.mult * Real.log (w ((x^2 : (𝓞 K)ˣ) : K))) = 0) :
    ∀ i j : InfinitePlace K, n i = n j := by
  apply parallel_exponents_from_actual_units K n
  intro x
  have hx := horth x
  have hs : (∑ w : InfinitePlace K, (n w : ℝ) *
        (w.mult * Real.log (w ((x^2 : (𝓞 K)ˣ) : K)))) =
      2 * (∑ w : InfinitePlace K, (n w : ℝ) *
        (w.mult * Real.log (w (x : K)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    have hp : ((x^2 : (𝓞 K)ˣ) : K) = (x : K)^2 := by simp
    rw [hp, map_pow, Real.log_pow]
    push_cast
    ring
  rw [hs] at hx
  linarith

end
end PaperIIClean.Manuscript.PurityObstruction
#print axioms PaperIIClean.Manuscript.PurityObstruction.parallel_exponents_from_unit_squares
