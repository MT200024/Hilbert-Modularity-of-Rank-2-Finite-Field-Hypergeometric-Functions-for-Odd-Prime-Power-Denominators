import PaperIIClean.SevenFontaine38
import Mathlib.RingTheory.Perfectoid.BDeRham

/-! #38: specialize the splitting-field coordinate comparison to
Mathlib's BDeRham ring. The missing Galois action, fixed-ring identity
B_dR^{G_L}=L and its filtration intersection are explicit literature
inputs, not asserted by the definition of BDeRham. -/
namespace PaperIIClean.Manuscript.FinitePeriod
noncomputable section
variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬ IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
local instance : CommRing (BDeRham R p) := by
  unfold BDeRham
  infer_instance
variable {L H I : Type*} [Field L] [Group H]

theorem fontaine_split_fixed_coordinates
    (act : H →* (BDeRham R p ≃+* BDeRham R p))
    (j : L →+* BDeRham R p)
    (hfixed : ∀ b : BDeRham R p, (∀ h : H, act h b = b) ↔ b ∈ Set.range j)
    (x : I → BDeRham R p) :
    (∀ h : H, ∀ i, act h (x i) = x i) ↔
      ∃ y : I → L, ∀ i, j (y i) = x i := by
  classical
  constructor
  · intro hx
    have he : ∀ i, ∃ y : L, j y = x i := fun i =>
      (hfixed (x i)).mp (fun h => hx h i)
    choose y hy using he
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩ h i
    exact ((hfixed (x i)).mpr ⟨y i,hy i⟩) h

theorem fontaine_split_filtration_on_fixed_coordinates
    (j : L →+* BDeRham R p) (Fil : ℤ → Set (BDeRham R p))
    (h0 : ∀ n ≤ 0, ∀ y : L, j y ∈ Fil n)
    (h1 : ∀ n > 0, ∀ y : L, j y ∈ Fil n ↔ y = 0) :
    (∀ n ≤ 0, ∀ y : I → L, ∀ i, j (y i) ∈ Fil n) ∧
    (∀ n > 0, ∀ y : I → L, (∀ i, j (y i) ∈ Fil n) ↔ y = 0) := by
  refine ⟨fun n hn y i => h0 n hn (y i),?_⟩
  intro n hn y
  constructor
  · intro hy
    funext i
    exact (h1 n hn (y i)).mp (hy i)
  · intro hy
    subst y
    exact fun i => (h1 n hn 0).mpr rfl

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.fontaine_split_fixed_coordinates
#print axioms PaperIIClean.Manuscript.FinitePeriod.fontaine_split_filtration_on_fixed_coordinates
