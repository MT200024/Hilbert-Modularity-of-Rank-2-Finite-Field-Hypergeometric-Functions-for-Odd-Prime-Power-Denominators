import Prop15CyclicPresentation
namespace PaperIIExternal.NormalizedEuler
open Polynomial
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (n p : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi n))]
  [Fact (Irreducible (kummerPolynomial K xi (n*p)))]
variable (b : Bool)
local notation "A" => eulerChart K xi n b
local notation "B" => eulerChart K xi (n*p) b
local notation "E" => EulerField K xi (n*p)


set_option maxHeartbeats 8000000 in
theorem cyclicChart_finite_free_rank (hn : n ≠ 0) (hp : p ≠ 0) :
    letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
    Module.Finite A B ∧ Module.Free A B ∧ Module.finrank A B = p := by
  letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
  let e : Module.Basis (Fin p) A B := cyclicChartBasis K xi n p b hn hp
  refine ⟨Module.Finite.of_basis e, Module.Free.of_basis e, ?_⟩
  rw [Module.finrank_eq_card_basis e, Fintype.card_fin]

end
end PaperIIExternal.NormalizedEuler
#print axioms PaperIIExternal.NormalizedEuler.cyclicChart_finite_free_rank
