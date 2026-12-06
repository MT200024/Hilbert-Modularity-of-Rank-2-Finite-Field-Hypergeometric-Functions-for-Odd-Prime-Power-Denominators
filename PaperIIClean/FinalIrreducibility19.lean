import PaperIIClean.AbsoluteIrreducibility19

/-! #19: an invariant nonzero dual vector gives a stable kernel in
the original representation. Its kernel is neither top nor bottom in
dimension two. This is the dual obstruction, not geometric purity. -/
namespace PaperIIClean.Manuscript.PurityObstruction
variable {E G V : Type*} [Field E] [Group G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]

theorem no_dual_eigenfunctional_of_irreducible_rank_two
    (rho : Representation E G V) (hr : Module.finrank E V = 2)
    (hirr : ∀ S : Submodule E V,
      (∀ g v, v ∈ S → rho g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (f : V →ₗ[E] E) (hf : f ≠ 0)
    (chi : G →* E)
    (heq : ∀ g v, f (rho g v) = chi g * f v) : False := by
  have hstable : ∀ g v, v ∈ f.ker → rho g v ∈ f.ker := by
    intro g v hv
    change f v = 0 at hv
    change f (rho g v) = 0
    rw [heq,hv,mul_zero]
  rcases hirr f.ker hstable with hb | ht
  · have hi := LinearMap.ker_eq_bot.mp hb
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    rw [hr,Module.finrank_self] at hd
    omega
  · apply hf
    ext v
    have hv : v ∈ f.ker := by rw [ht]; trivial
    exact hv
end PaperIIClean.Manuscript.PurityObstruction
#print axioms PaperIIClean.Manuscript.PurityObstruction.no_dual_eigenfunctional_of_irreducible_rank_two
