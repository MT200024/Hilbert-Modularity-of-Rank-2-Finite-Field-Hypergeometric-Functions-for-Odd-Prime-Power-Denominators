import PaperIIClean.ParallelDescent38
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Lemma #38 (lines 2738--2756): prove the finite Galois descent
dimension and degree-zero filtration on the actual fixed submodule.
The invariant basis is constructed from semilinear reconstruction
and interpolation at primitive conjugates; it is no longer an input.
The Fontaine period-ring action and identification of its filtered
invariants with this finite descent model remain separate obligations. -/
namespace PaperIIClean.Manuscript.FinitePeriod
noncomputable section
variable {K L V : Type*} [Field K] [Field L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [Fintype (L ≃ₐ[K] L)]
  [DecidableEq (L ≃ₐ[K] L)] [AddCommGroup V] [Module K V]
  [Module L V] [IsScalarTower K L V] [FiniteDimensional L V]

theorem canonical_invariants_rank_and_filtration
    (act : (L ≃ₐ[K] L) → V →+ V)
    (hone : ∀ v, act 1 v = v)
    (hmul : ∀ g h v, act g (act h v) = act (g*h) v)
    (hsmul : ∀ g (a : L) v, act g (a • v) = g a • act g v)
    (FilExt : ℤ → Submodule K V)
    (hzero : ∀ i, i ≤ 0 → FilExt i = ⊤)
    (hpos : ∀ i, 0 < i → FilExt i = ⊥) :
    let S := semilinearFixedSubmodule act hsmul
    Module.finrank K S = Module.finrank L V ∧
      (∀ i, i ≤ 0 → (FilExt i).comap S.subtype = ⊤) ∧
      (∀ i, 0 < i → (FilExt i).comap S.subtype = ⊥) := by
  classical
  obtain ⟨s,b,hb⟩ := semilinear_invariant_basis_exists act hone hmul hsmul
  letI : Fintype s := FiniteDimensional.fintypeBasisIndex b
  exact invariant_dimension_and_zero_filtration act hsmul b hb FilExt hzero hpos

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.canonical_invariants_rank_and_filtration
