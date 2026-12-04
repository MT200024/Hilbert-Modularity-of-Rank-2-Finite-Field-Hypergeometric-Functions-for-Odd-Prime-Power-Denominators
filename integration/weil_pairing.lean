import Weil.AlgebraicGeometry.EtaleCohomology.Duality.AlternatingPoincareDualityConstantSystem

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
noncomputable section
universe u
namespace PaperII.NativeWeil

/-- Alternating duality on the actual first cohomology of a smooth proper
geometrically connected curve over a finite field. This is a Frobenius
pairing, not yet the rational polarization of the manuscript's Jacobian. -/
theorem curve_degree_one_pairing (B : BigEtaleSite.{u}) (S : B.Scheme)
    {k : Type u} [Field k] [Fintype k] (f : S.1 ⟶ Spec (.of k))
    [IsProper f] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ℓ ≠ ringChar k)]
    [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace (Stacks.Frobenius.fieldBaseChange (Over.mk f) (AlgebraicClosure k))] :
    ∃ (β : LinearMap.BilinForm ℚ_[ℓ] (Weil.rationalCohomology B S f ℓ 1))
      (hc : ((Fintype.card k : ℚ_[ℓ]) ^ (1 : ℕ)) ≠ 0),
      β.IsFrobeniusDuality (Weil.rationalFrobenius B S f ℓ 1)
        (Weil.rationalFrobenius B S f ℓ 1) (Units.mk0 _ hc) ∧ β.IsAlt := by
  exact Weil.exists_alternating_isFrobeniusDuality_rationalFrobenius B S f ℓ 1 (by decide)

end PaperII.NativeWeil
