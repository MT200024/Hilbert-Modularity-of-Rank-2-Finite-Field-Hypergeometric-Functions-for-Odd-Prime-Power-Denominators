import PaperIIClean.ResidualFrobeniusDensity
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Apply the existing purity contradiction on the actual scalar extension
of the given representation, not an unrelated representation. Purity and
global rank-one classification must still be established geometrically. -/
namespace PaperIIClean.Manuscript.PurityObstruction
open scoped TensorProduct
noncomputable section
variable {E L G V : Type*} [Field E] [Field L] [Algebra E L]
  [Group G] [AddCommGroup V] [Module E V]

def scalarExtendedAction (rho : Representation E G V) :
    Representation L G (L ⊗[E] V) where
  toFun g := (rho g).baseChange L
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearMap.baseChange_mul]

theorem scalar_extended_rank_two_irreducible
    [FiniteDimensional E V]
    (rho : Representation E G V) (hV : Module.finrank E V = 2)
    (fr : G) (q : ℝ) (hq : 1 < q) (absVal : L → ℝ)
    (hpurity : ∀ v : L ⊗[E] V, v ≠ 0 → ∀ t : L,
      scalarExtendedAction rho fr v = t • v → (absVal t)^2 = q)
    (hclassification : ∀ (v : L ⊗[E] V) (chi : G →* L), v ≠ 0 →
      (∀ g, scalarExtendedAction rho g v = chi g • v) →
      ∃ n : ℤ, absVal (chi fr) = q ^ (-n)) :
    ∀ S : Submodule L (L ⊗[E] V),
      (∀ g v, v ∈ S → scalarExtendedAction rho g v ∈ S) →
      S = ⊥ ∨ S = ⊤ := by
  apply rank_two_irreducible_from_purity (scalarExtendedAction rho)
    (by rw [Module.finrank_baseChange, hV]) fr q hq absVal hpurity hclassification

/-- Every eigencharacter on a nonzero invariant vector is nonvanishing,
so the rank-one global classification is applied to a genuine character. -/
theorem invariant_character_ne_zero (chi : G →* L) (g : G) : chi g ≠ 0 := by
  intro h
  have hh : chi g * chi g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, zero_mul] at hh
  exact zero_ne_one hh

end
end PaperIIClean.Manuscript.PurityObstruction
#print axioms PaperIIClean.Manuscript.PurityObstruction.scalarExtendedAction
#print axioms PaperIIClean.Manuscript.PurityObstruction.scalar_extended_rank_two_irreducible
#print axioms PaperIIClean.Manuscript.PurityObstruction.invariant_character_ne_zero
