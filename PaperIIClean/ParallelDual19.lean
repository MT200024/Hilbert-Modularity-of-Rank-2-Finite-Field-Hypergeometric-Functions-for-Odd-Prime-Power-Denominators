import PaperIIClean.FinalIrreducibility19
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! #19: the full invariant-subspace argument on the actual linear
dual space with the contragredient action, using the already verified
rank-two kernel obstruction. Geometric purity and de Rham character
classification of the original representation remain external. -/
namespace PaperIIClean.Manuscript.PurityObstruction
variable {E G V : Type*} [Field E] [Group G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]

theorem contragredient_irreducible_rank_two
    (rho : Representation E G V)
    (rhoD : Representation E G (Module.Dual E V))
    (hdual : ∀ g (f : Module.Dual E V) v,
      rhoD g f v = f (rho g⁻¹ v))
    (hr : Module.finrank E V = 2)
    (hirr : ∀ S : Submodule E V,
      (∀ g v, v ∈ S → rho g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∀ S : Submodule E (Module.Dual E V),
      (∀ g v, v ∈ S → rhoD g v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  intro S hs
  by_cases hb : S = ⊥
  · exact Or.inl hb
  right
  by_contra ht
  have hd : Module.finrank E (Module.Dual E V) = 2 := by
    rw [Subspace.dual_finrank_eq, hr]
  have hlt := Submodule.finrank_lt ht
  rw [hd] at hlt
  have hn : Module.finrank E S ≠ 0 := fun h => hb (Submodule.finrank_eq_zero.mp h)
  have h1 : Module.finrank E S = 1 := by omega
  obtain ⟨f,chi,hf,_,he⟩ := invariant_line_character rhoD S h1 hs
  let invChi : G →* E :=
    { toFun := fun g => chi g⁻¹
      map_one' := by simp
      map_mul' := by intro g h; rw [mul_inv_rev, map_mul, mul_comm] }
  apply no_dual_eigenfunctional_of_irreducible_rank_two rho hr hirr f hf invChi
  intro g v
  have h := congrArg (fun a : Module.Dual E V => a v) (he g⁻¹)
  rw [hdual, inv_inv] at h
  exact h

end PaperIIClean.Manuscript.PurityObstruction
#print axioms PaperIIClean.Manuscript.PurityObstruction.contragredient_irreducible_rank_two
