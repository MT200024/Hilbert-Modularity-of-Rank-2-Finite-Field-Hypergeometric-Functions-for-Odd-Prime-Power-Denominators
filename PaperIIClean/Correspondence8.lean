import PaperIIClean.ActualFrobeniusConvention

/-! Manuscript lines 807--835. The decomposition-to-residue map is
a typed group homomorphism; its value at an arithmetic lift is the
q-power field automorphism. The inverse lift and transport of
pullback to the generic fibre are deduced. Actual smooth proper
base change and the etale cohomology functor remain literature inputs. -/
namespace PaperIIClean.Manuscript.FrobeniusConvention
noncomputable section
variable (k L : Type*) [Field k] [Fintype k] [Field L]
  [Algebra k L] [Algebra.IsAlgebraic k L]
variable {D E V W : Type*} [Group D] [Field E]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

theorem inverse_lift_on_residue
    (res : D →* (L ≃ₐ[k] L)) (a : D)
    (ha : res a = arithmeticFrobenius k L) :
    res a⁻¹ = geometricFrobenius k L := by
  rw [map_inv, ha]
  rfl

theorem generic_geometric_frobenius_pullback
    (res : D →* (L ≃ₐ[k] L)) (a : D)
    (ha : res a = arithmeticFrobenius k L)
    (P : (L ≃ₐ[k] L) → (V ≃ₗ[E] V))
    (hone : P 1 = 1) (hmul : ∀ g h, P (g*h) = P h * P g)
    (rho : D →* (W ≃ₗ[E] W)) (e : W ≃ₗ[E] V)
    (he : ∀ g x, e (rho g x) =
      actionOfPullback k L P hone hmul (res g) (e x))
    (x : W) :
    e (rho a⁻¹ x) = P (arithmeticFrobenius k L) (e x) := by
  rw [he, inverse_lift_on_residue k L res a ha,
    geometric_action_is_arithmetic_pullback]

end
end PaperIIClean.Manuscript.FrobeniusConvention
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.inverse_lift_on_residue
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.generic_geometric_frobenius_pullback
