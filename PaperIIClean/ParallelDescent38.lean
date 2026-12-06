import PaperIIClean.FinalFinite38

/-! #38: the filtration over the base field is defined by intersection
with the actual semilinear invariant submodule. An invariant basis is
an explicit Galois-descent input. This is not a construction of the
Fontaine de Rham period comparison. -/
namespace PaperIIClean.Manuscript.FinitePeriod
noncomputable section
variable {K L V : Type*} [Field K] [Field L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [Fintype (L ≃ₐ[K] L)]
  [DecidableEq (L ≃ₐ[K] L)] [AddCommGroup V] [Module K V]
  [Module L V] [IsScalarTower K L V]

theorem invariant_dimension_and_zero_filtration
    {ι : Type*} [Fintype ι]
    (act : (L ≃ₐ[K] L) → V →+ V)
    (hsmul : ∀ g (a : L) v, act g (a • v) = g a • act g v)
    (b : Module.Basis ι L V) (hb : ∀ g i, act g (b i) = b i)
    (FilExt : ℤ → Submodule K V)
    (hzero : ∀ i, i ≤ 0 → FilExt i = ⊤)
    (hpos : ∀ i, 0 < i → FilExt i = ⊥) :
    let S := semilinearFixedSubmodule act hsmul
    Module.finrank K S = Module.finrank L V ∧
      (∀ i, i ≤ 0 → (FilExt i).comap S.subtype = ⊤) ∧
      (∀ i, 0 < i → (FilExt i).comap S.subtype = ⊥) := by
  dsimp only
  obtain ⟨e⟩ := invariant_rank_eq_card act hsmul b hb
  refine ⟨?_, ?_, ?_⟩
  · rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card,
      Module.finrank_eq_card_basis b]
  · intro i hi
    rw [hzero i hi]
    simp
  · intro i hi
    rw [hpos i hi]
    ext x
    simp

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.invariant_dimension_and_zero_filtration
