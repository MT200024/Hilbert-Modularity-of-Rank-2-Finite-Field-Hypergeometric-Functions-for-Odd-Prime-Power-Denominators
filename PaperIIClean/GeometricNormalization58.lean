import PaperIIClean.FiniteEtaleFixed8
import PaperIIClean.AssemblyGoodNormalization5

/-! Join #8 to #5 at the same finite residue field, same inverse
arithmetic lift, and same coefficient representation. GPRV Definition
8.11 and Theorem 8.15 refer to the effective motive (primitive H1
with Jacobi normalization). The effective pullback comparison and
trace theorem are explicit literature inputs. No assertion that an
arbitrary representation is the GPRV motive is proved here. -/
namespace PaperIIClean.Manuscript.FrobeniusConvention
open PaperIIClean.Manuscript.Normalization
noncomputable section
variable {k L : Type*} [Field k] [Fintype k] [Field L]
  [Algebra k L] [Algebra.IsAlgebraic k L]
variable {D G E V W : Type*} [Group D] [Group G] [Field E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]

/-- Explicit #8 comparison of a decomposition-group lift with the
actual q-power automorphism and its contravariant pullback. -/
theorem geometric_trace_transport
    (lift : D →* G) (res : D →* (L ≃ₐ[k] L)) (a : D)
    (ha : res a = arithmeticFrobenius k L)
    (pb : (L ≃ₐ[k] L) → (W ≃ₗ[E] W))
    (hone : pb 1 = 1) (hmul : ∀ g h, pb (g*h) = pb h * pb g)
    (rho : Representation E G V) (e : V ≃ₗ[E] W)
    (he : ∀ g x, e (rho (lift g) x) =
      actionOfPullback k L pb hone hmul (res g) (e x)) :
    LinearMap.trace E V (rho (lift a⁻¹)) =
      LinearMap.trace E W (pb (arithmeticFrobenius k L)).toLinearMap := by
  apply trace_of_intertwining _ _ e
  intro x
  rw [he, inverse_lift_on_residue k L res a ha,
    geometric_action_is_arithmetic_pullback] <;> rfl

/-- The Jacobi factor of Definition 8.11 must be included, not
silently replaced by the untwisted primitive H1. The input is the
effective generic-to-special comparison with that scalar action. -/
theorem geometric_trace_transport_twisted
    (lift : D →* G) (res : D →* (L ≃ₐ[k] L)) (a : D)
    (ha : res a = arithmeticFrobenius k L)
    (pb : (L ≃ₐ[k] L) → (W ≃ₗ[E] W))
    (hone : pb 1 = 1) (hmul : ∀ g h, pb (g*h) = pb h * pb g)
    (rho : Representation E G V) (e : V ≃ₗ[E] W)
    (jacobi : D →* Eˣ)
    (he : ∀ g x, e (rho (lift g) x) = (jacobi g : E) •
      actionOfPullback k L pb hone hmul (res g) (e x)) :
    LinearMap.trace E V (rho (lift a⁻¹)) =
      LinearMap.trace E W ((jacobi a⁻¹ : E) •
        (pb (arithmeticFrobenius k L)).toLinearMap) := by
  apply trace_of_intertwining _ _ e
  intro x
  rw [he, inverse_lift_on_residue k L res a ha,
    geometric_action_is_arithmetic_pullback] <;> rfl

/-- #8 point-counting identity on full H1, transported to the same
geometric lift. The positive iteration and Lefschetz input are
kept separate from the rank-two effective trace. -/
theorem geometric_h1_trace_from_fixed_points
    (lift : D →* G) (res : D →* (L ≃ₐ[k] L)) (a : D)
    (ha : res a = arithmeticFrobenius k L)
    (pb : (L ≃ₐ[k] L) → (W ≃ₗ[E] W))
    (hone : pb 1 = 1) (hmul : ∀ g h, pb (g*h) = pb h * pb g)
    (rho : Representation E G V) (e : V ≃ₗ[E] W)
    (he : ∀ g x, e (rho (lift g) x) =
      actionOfPullback k L pb hone hmul (res g) (e x))
    (points : ℕ)
    (hL : (points : E) = 1 -
      LinearMap.trace E W (pb (arithmeticFrobenius k L)).toLinearMap +
      (Fintype.card k : E)) :
    LinearMap.trace E V (rho (lift a⁻¹)) =
      (Fintype.card k : E) + 1 - (points : E) := by
  rw [geometric_trace_transport lift res a ha pb hone hmul rho e he]
  linear_combination hL

/-- Connect the already verified finite-field normalization directly
to the GPRV effective point-counting trace, using the #8 inverse
lift and explicit Jacobi correction. This uses the universal
generator identity rather than choosing a different representation
for the two formulas. -/
theorem normalized_trace_from_geometric_pullback
    [HasEnoughRootsOfUnity E (Monoid.exponent kˣ)]
    [NeZero (Fintype.card k-1)] [Fintype (MulChar k E)]
    (N m : ℕ) (chi : MulChar k E) (hc : orderOf chi = N)
    (psi : AddChar k E) (hpsi : psi ≠ 1) (t : k)
    (lift : D →* G) (res : D →* (L ≃ₐ[k] L)) (a : D)
    (ha : res a = arithmeticFrobenius k L)
    (pb : (L ≃ₐ[k] L) → (W ≃ₗ[E] W))
    (hone : pb 1 = 1) (hmul : ∀ g h, pb (g*h) = pb h * pb g)
    (rho : Representation E G V) (cmp : V ≃ₗ[E] W)
    (jacobi : D →* Eˣ)
    (he : ∀ g x, cmp (rho (lift g) x) = (jacobi g : E) •
      actionOfPullback k L pb hone hmul (res g) (cmp x))
    (hGPRV : ∀ (e : Multiplicative (ZMod (Fintype.card k-1)) ≃* MulChar k E)
      (u : (ZMod (Fintype.card k-1))ˣ),
      e (Multiplicative.ofAdd (((Fintype.card k-1)/N : ℕ) :
        ZMod (Fintype.card k-1))) = chi →
      e (Multiplicative.ofAdd ((u : ZMod (Fintype.card k-1)) *
        (((Fintype.card k-1)/N : ℕ) : ZMod (Fintype.card k-1)))) = chi⁻¹ →
      LinearMap.trace E W ((jacobi a⁻¹ : E) •
        (pb (arithmeticFrobenius k L)).toLinearMap) =
        gprvSymmetricSum (Fintype.card k-1) e u
          ((m*((Fintype.card k-1)/N) : ℕ) : ZMod (Fintype.card k-1)) psi t) :
    mccarthySymmetricSum (Fintype.card k-1) (chi^m) psi t =
      LinearMap.trace E V (rho (lift a⁻¹)) := by
  apply trace_from_prescribed_order_character chi N m hc psi hpsi t rho (lift a⁻¹)
  intro e u h1 h2
  rw [geometric_trace_transport_twisted lift res a ha pb hone hmul rho cmp jacobi he]
  exact hGPRV e u h1 h2

end
end PaperIIClean.Manuscript.FrobeniusConvention
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.geometric_trace_transport
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.geometric_trace_transport_twisted
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.geometric_h1_trace_from_fixed_points
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.normalized_trace_from_geometric_pullback
