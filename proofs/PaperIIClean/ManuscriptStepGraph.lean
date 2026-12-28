import PaperIIClean.LabelledGraphTransfer
import PaperIIClean.TraceComparison8

/-! Consequences of transfer for the labelled quotient. Equivariance
on the graph gives trace transport and detects invariant lines. -/
namespace PaperIIClean.Manuscript.LabelledGraph
open PaperIIClean.Module6B
open PaperIIClean.Manuscript.FrobeniusConvention
noncomputable section
variable {K G V W Z : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]
variable (J : V ≃ₗ[K] W) (pull : Z →ₗ[K] (V × W)) (push : (V × W) →ₗ[K] Z)
  (hpush : ∀ z, push (pull z) = (2 : K) • z)
  (hpull : ∀ u, pull (push u) = u + graphSwap J u)

/- The quotient correspondence already acts by the sum of the
two inverse labels, without assuming a scalar action downstairs. -/
include hpush hpull in
theorem quotient_rotation_scalar (s : Module.End K (V × W)) (a : K)
    (hs : ∀ z, s (pull z) = (a • (pull z).1, a⁻¹ • (pull z).2)) (z : Z) :
    push (s (pull z)) = (a + a⁻¹) • z := by
  apply (labelledTransferEquiv J pull push hpush hpull).injective
  change (pull (push (s (pull z)))).1 = (pull ((a + a⁻¹) • z)).1
  rw [hpull, hs, map_smul]
  change a • (pull z).1 + J.symm (a⁻¹ • (pull z).2) = (a + a⁻¹) • (pull z).1
  rw [labelled_pull_graph J pull push hpush hpull z, map_smul, J.symm_apply_apply, add_smul]

variable (A : Representation K G Z) (B : Representation K G V) (C : Representation K G W)
  (heq : ∀ g z, pull (A g z) = (B g (pull z).1, C g (pull z).2))

include hpush hpull heq in
theorem quotient_trace_eq_label [FiniteDimensional K Z] [FiniteDimensional K V] (g : G) :
    LinearMap.trace K Z (A g) = LinearMap.trace K V (B g) := by
  apply trace_of_intertwining _ _ (labelledTransferEquiv J pull push hpush hpull)
  intro z
  exact congrArg Prod.fst (heq g z)

include hpush hpull heq in
theorem quotient_no_eigenline
    (hB : ∀ (c : G → K) (v : V), (∀ g, B g v = c g • v) → v = 0)
    (c : G → K) (z : Z) (hz : ∀ g, A g z = c g • z) : z = 0 := by
  let e := labelledTransferEquiv J pull push hpush hpull
  apply e.injective
  rw [map_zero]
  apply hB c
  intro g
  have h : e (A g z) = B g (e z) := congrArg Prod.fst (heq g z)
  rw [← h, hz, map_smul]

end
end PaperIIClean.Manuscript.LabelledGraph
