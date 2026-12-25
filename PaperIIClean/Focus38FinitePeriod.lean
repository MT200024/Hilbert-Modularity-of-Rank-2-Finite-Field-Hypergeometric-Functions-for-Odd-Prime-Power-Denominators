import PaperIIClean.RaynaudDescent

/-! Lemma 4.15 (#38), finite period and inertia image, and transfer of
degree-zero filtration along an injective comparison. The actual
de Rham comparison, Galois descent of filtered dimension and labelled
Hodge--Tate identification are separate literature obligations. -/
namespace PaperIIClean.Manuscript.FinitePeriod
variable {G Q M : Type*} [Group G] [Group Q] [Monoid M] [Finite Q]

theorem finite_period_and_inertia_image
    (pi : G →* Q) (sigma : G →* M) (hp : Function.Surjective pi)
    (hk : ∀ g, pi g = 1 → sigma g = 1) (I : Subgroup G) :
    (Set.range sigma).Finite ∧
      (Set.range (fun i : I => sigma (i : G))).Finite := by
  have h := Module13.finite_image_of_finite_quotient pi sigma hp hk
  refine ⟨h, h.subset ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨(i : G), rfl⟩

section Filtration
variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W]

/-- An injective comparison reflecting membership transports the
degree-zero decreasing filtration. No period-ring comparison is assumed
to have been constructed by this declaration. -/
theorem filtration_zero_from_comparison
    (f : V →ₗ[E] W) (hf : Function.Injective f)
    (Fil : ℤ → Submodule E V) (FilExt : ℤ → Submodule E W)
    (hcompare : ∀ i x, x ∈ Fil i ↔ f x ∈ FilExt i)
    (hzero : ∀ i, i ≤ 0 → FilExt i = ⊤)
    (hpos : ∀ i, 0 < i → FilExt i = ⊥) :
    (∀ i, i ≤ 0 → Fil i = ⊤) ∧
      (∀ i, 0 < i → Fil i = ⊥) := by
  constructor
  · intro i hi
    ext x
    rw [hcompare, hzero i hi]
    simp
  · intro i hi
    ext x
    rw [hcompare, hpos i hi]
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      apply hf
      simpa only [map_zero] using hx
    · intro hx
      rw [hx, map_zero]

end Filtration
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.finite_period_and_inertia_image
#print axioms PaperIIClean.Manuscript.FinitePeriod.filtration_zero_from_comparison
