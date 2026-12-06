import PaperIIClean.IntegratedPurity19
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! Replace the unit logarithm span hypothesis by the actual Mathlib
Dirichlet theorem. The rank-one global class field and de Rham
classification still supplies the orthogonality premise. -/
namespace PaperIIClean.Manuscript.PurityObstruction
open NumberField NumberField.Units NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open scoped BigOperators
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

theorem parallel_exponents_from_actual_units
    (n : InfinitePlace K → ℤ)
    (horth : ∀ x : (𝓞 K)ˣ,
      ∑ w : InfinitePlace K, (n w : ℝ) *
        (w.mult * Real.log (w (x : K))) = 0) :
    ∀ i j : InfinitePlace K, n i = n j := by
  classical
  let w : InfinitePlace K := w₀
  let f : logSpace K →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ j, ((n j.val : ℝ) - (n w : ℝ)) * v j
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        change (∑ j, ((n j.val : ℝ) - (n w : ℝ))*(a*x j)) =
          a*(∑ j, ((n j.val : ℝ) - (n w : ℝ))*x j)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  have hlog (x : (𝓞 K)ˣ) : f (logEmbedding K (Additive.ofMul x)) = 0 := by
    have h := horth x
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)] at h
    change (n w : ℝ) * (w.mult * Real.log (w (x : K))) +
      (∑ j : {v : InfinitePlace K // v ≠ w₀},
        (n j.val : ℝ) * (j.val.mult * Real.log (j.val (x : K)))) = 0 at h
    change (∑ j : {v : InfinitePlace K // v ≠ w₀},
      ((n j.val : ℝ) - (n w : ℝ)) * logEmbedding K (Additive.ofMul x) j) = 0
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_logEmbedding_component]
    simp only [logEmbedding_component]
    dsimp [w] at *
    linarith only [h]
  have hle : Submodule.span ℝ (unitLattice K : Set (logSpace K)) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,rfl⟩
    exact hlog x.toMul
  rw [unitLattice_span_eq_top] at hle
  have hparallel (i : InfinitePlace K) : n i = n w := by
    by_cases hi : i = w
    · rw [hi]
    · let j : {v : InfinitePlace K // v ≠ w₀} := ⟨i,hi⟩
      let v : logSpace K := Pi.single j 1
      have hz : f v = 0 := hle Submodule.mem_top
      change (∑ t, ((n t.val : ℝ) - (n w : ℝ)) * v t) = 0 at hz
      rw [Finset.sum_eq_single j] at hz
      · have hh : (n i : ℝ) - (n w : ℝ) = 0 := by simpa [v,j] using hz
        exact_mod_cast (sub_eq_zero.mp hh)
      · intro t _ ht
        simp [v, Pi.single_eq_of_ne ht]
      · simp
  intro i j
  exact (hparallel i).trans (hparallel j).symm

end
end PaperIIClean.Manuscript.PurityObstruction
#print axioms PaperIIClean.Manuscript.PurityObstruction.parallel_exponents_from_actual_units
