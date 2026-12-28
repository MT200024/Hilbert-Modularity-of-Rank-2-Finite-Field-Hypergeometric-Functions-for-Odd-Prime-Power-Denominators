import PaperIIClean.ActualFrobeniusConvention
import PaperIIClean.TraceComparison8

/-! #8. One intertwiner for geometric Frobenius suffices for all extension
degrees. The special fibre trace formula is still an explicit input. -/
namespace PaperIIClean.Manuscript.FrobeniusConvention
noncomputable section
variable (k L : Type*) [Field k] [Fintype k] [Field L]
  [Algebra k L] [Algebra.IsAlgebraic k L]
variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E V] [FiniteDimensional E W]

theorem geometric_power_point_trace
    (P : (L ≃ₐ[k] L) → (V ≃ₗ[E] V))
    (hone : P 1 = 1) (hmul : ∀ g h, P (g * h) = P h * P g)
    (rho : (L ≃ₐ[k] L) →* (W ≃ₗ[E] W)) (e : W ≃ₗ[E] V)
    (he : ∀ g x, e (rho g x) = actionOfPullback k L P hone hmul g (e x))
    (j points : ℕ)
    (hL : (points : E) = 1 -
      LinearMap.trace E V (((P (arithmeticFrobenius k L)).toLinearMap : Module.End E V) ^ j) + (Fintype.card k : E)^j) :
    LinearMap.trace E W (((rho (geometricFrobenius k L)).toLinearMap : Module.End E W) ^ j) =
      (Fintype.card k : E)^j + 1 - (points : E) := by
  let A : Module.End E W := (rho (geometricFrobenius k L)).toLinearMap
  let B : Module.End E V := (P (arithmeticFrobenius k L)).toLinearMap
  have step (x : W) : e (A x) = B (e x) :=
    transport_geometric_action k L P hone hmul rho e he x
  have powers (n : ℕ) (x : W) : e ((A ^ n) x) = (B ^ n) (e x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, step, ih]
  exact generic_h1_point_trace (A ^ j) (B ^ j) e (powers j) (Fintype.card k) j points hL

end
end PaperIIClean.Manuscript.FrobeniusConvention
