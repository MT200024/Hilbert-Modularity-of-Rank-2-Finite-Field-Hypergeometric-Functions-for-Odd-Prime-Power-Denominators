import PaperIIClean.CanonicalFiniteDescent38
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The actual canonical finite descent map L tensor invariants -> V
is bijective, rather than merely an abstract equality of dimensions.
This is not yet the B_dR comparison theorem. -/
namespace PaperIIClean.Manuscript.FinitePeriod
open scoped TensorProduct
noncomputable section
variable {K L V : Type*} [Field K] [Field L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [Fintype (L ≃ₐ[K] L)]
  [DecidableEq (L ≃ₐ[K] L)] [AddCommGroup V] [Module K V]
  [Module L V] [IsScalarTower K L V] [FiniteDimensional L V]

theorem canonical_descent_map_bijective
    (act : (L ≃ₐ[K] L) → V →+ V)
    (hone : ∀ v, act 1 v = v)
    (hmul : ∀ g h v, act g (act h v) = act (g*h) v)
    (hsmul : ∀ g (a : L) v, act g (a • v) = g a • act g v) :
    let S := semilinearFixedSubmodule act hsmul
    Function.Bijective (S.subtype.liftBaseChange L) := by
  classical
  let S := semilinearFixedSubmodule act hsmul
  let f := S.subtype.liftBaseChange L
  obtain ⟨s,b,hb⟩ := semilinear_invariant_basis_exists act hone hmul hsmul
  letI : Fintype s := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨e⟩ := invariant_rank_eq_card act hsmul b hb
  letI : FiniteDimensional K S := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have hs : Function.Surjective f := by
    intro v
    refine ⟨∑ i : s, (b.repr v i) ⊗ₜ[K] (⟨b i,fun g => hb g i⟩ : S),?_⟩
    simp only [map_sum, f, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply]
    exact b.sum_repr v
  have hd : Module.finrank L (L ⊗[K] S) = Module.finrank L V := by
    rw [Module.finrank_baseChange, ← e.finrank_eq,
      Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis b]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.canonical_descent_map_bijective
