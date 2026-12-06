import PaperIIClean.ActualBoundary38
import PaperIIClean.InvariantRank38

/-! #38: on the constructed quotient (not a separate representation),
combine finite Galois and inertia image with the filtered comparison.
The actual Fontaine comparison is an explicit outstanding input. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {K G V Q D Dext : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [Group Q] [Finite Q]
  [AddCommGroup D] [Module K D] [AddCommGroup Dext] [Module K Dext]

theorem constructed_period_filtered_descent
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hdiff : ∀ h ∈ H, ∀ v, rho h v - v ∈
      Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hker : ∀ g, pi g = 1 → g ∈ H) (I : Subgroup G)
    (f : D →ₗ[K] Dext) (hf : Function.Injective f)
    (Fil : ℤ → Submodule K D) (FilExt : ℤ → Submodule K Dext)
    (hcompare : ∀ i x, x ∈ Fil i ↔ f x ∈ FilExt i)
    (hzero : ∀ i, i ≤ 0 → FilExt i = ⊤)
    (hpos : ∀ i, 0 < i → FilExt i = ⊥) :
    (Set.range (descendedPeriodRepresentation rho H chi hnormal)).Finite ∧
      (Set.range (fun i : I =>
        descendedPeriodRepresentation rho H chi hnormal (i : G))).Finite ∧
      (∀ i, i ≤ 0 → Fil i = ⊤) ∧ (∀ i, 0 < i → Fil i = ⊥) := by
  obtain ⟨hG,hI⟩ := constructed_period_finite_and_inertia
    rho H chi hnormal hdiff pi hp hker I
  obtain ⟨h0,h1⟩ := PaperIIClean.Manuscript.FinitePeriod.filtration_zero_from_comparison
    f hf Fil FilExt hcompare hzero hpos
  exact ⟨hG,hI,h0,h1⟩
end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.constructed_period_filtered_descent
