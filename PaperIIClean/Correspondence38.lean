import PaperIIClean.Focus38FinitePeriod

/-! Manuscript lines 2738--2755. Assemble finite Galois and inertia
image and degree-zero filtration descent in a single theorem.
The filtered comparison and dimension equality must be provided
by actual de Rham descent (Brinon--Conrad, Section 6.3).
This does not define or construct Fontaine's period rings. -/
namespace PaperIIClean.Manuscript.FinitePeriod
variable {G Q M E V W : Type*} [Group G] [Group Q] [Monoid M]
  [Finite Q] [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W]

theorem finite_period_filtered_descent
    (pi : G →* Q) (sigma : G →* M) (hp : Function.Surjective pi)
    (hk : ∀ g, pi g = 1 → sigma g = 1) (I : Subgroup G)
    (f : V →ₗ[E] W) (hf : Function.Injective f)
    (Fil : ℤ → Submodule E V) (FilExt : ℤ → Submodule E W)
    (hcompare : ∀ i x, x ∈ Fil i ↔ f x ∈ FilExt i)
    (hzero : ∀ i, i ≤ 0 → FilExt i = ⊤)
    (hpos : ∀ i, 0 < i → FilExt i = ⊥) :
    (Set.range sigma).Finite ∧
    (Set.range (fun i : I => sigma (i : G))).Finite ∧
    (∀ i, i ≤ 0 → Fil i = ⊤) ∧ (∀ i, 0 < i → Fil i = ⊥) := by
  obtain ⟨hG, hI⟩ := finite_period_and_inertia_image pi sigma hp hk I
  obtain ⟨h0, h1⟩ := filtration_zero_from_comparison f hf Fil FilExt
    hcompare hzero hpos
  exact ⟨hG, hI, h0, h1⟩

end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.finite_period_filtered_descent
