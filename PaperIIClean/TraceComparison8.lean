import PaperIIClean.NextBoundary8
import Mathlib.LinearAlgebra.Trace

/-! The actual Mathlib trace is transported by the generic-to-special
fibre intertwiner. The intertwiner and the Lefschetz formula still
need the cited etale-cohomological constructions. -/
namespace PaperIIClean.Manuscript.FrobeniusConvention
noncomputable section
variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E V] [FiniteDimensional E W]

theorem trace_of_intertwining
    (A : W →ₗ[E] W) (B : V →ₗ[E] V) (e : W ≃ₗ[E] V)
    (he : ∀ x, e (A x) = B (e x)) :
    LinearMap.trace E W A = LinearMap.trace E V B := by
  have h : e.conj A = B := by
    ext x
    change e (A (e.symm x)) = B x
    rw [he, e.apply_symm_apply]
  rw [← h, LinearMap.trace_conj']

theorem generic_h1_point_trace
    (A : W →ₗ[E] W) (B : V →ₗ[E] V) (e : W ≃ₗ[E] V)
    (he : ∀ x, e (A x) = B (e x))
    (q j points : ℕ)
    (hL : (points : E) = 1 - LinearMap.trace E V B + (q : E)^j) :
    LinearMap.trace E W A = (q : E)^j + 1 - (points : E) := by
  rw [trace_of_intertwining A B e he]
  exact h1_trace_of_point_count q j points 1 (LinearMap.trace E V B)
    ((q : E)^j) rfl rfl hL

end
end PaperIIClean.Manuscript.FrobeniusConvention
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.trace_of_intertwining
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.generic_h1_point_trace
