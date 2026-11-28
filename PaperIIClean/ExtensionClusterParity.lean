import PaperIIClean.CuspBranchClusters

/-! Transport the separated finite root pairing to an extension field.
The ordered embedding of value groups and compatibility of the two valuations
are explicit hypotheses. The geometric algebraic-closure valuation must still
be constructed or identified; no geometric reduction theorem is asserted. -/
namespace PaperIIClean.Module37
noncomputable section

variable {K E Γ Δ : Type*} [Field K] [Field E]
variable [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
variable (f : K →+* E) (w : Valuation K Γ) (u : Valuation E Δ)
local instance : DecidableEq K := Classical.decEq K
local instance : DecidableEq E := Classical.decEq E
variable (R : Finset K) (mate : K → K)

def imagePartner (y : E) : E := by
  classical
  exact if h : ∃ x ∈ R, f x = y then f (mate (Classical.choose h)) else y

theorem imagePartner_apply {x : K} (hx : x ∈ R) :
    imagePartner f R mate (f x) = f (mate x) := by
  classical
  unfold imagePartner
  split
  next h =>
    have he : Classical.choose h = x :=
      f.injective (Classical.choose_spec h).2
    rw [he]
  next h => exact (h ⟨x,hx,rfl⟩).elim

variable (e : Γ → Δ) (he : StrictMono e)
variable (hval : ∀ x : K, u (f x) = e (w x)) (δ : Γ)

/-- Separation and involutivity survive a compatible extension of valuations. -/
include he hval in
theorem image_pairing (h : Module34.Pairing w R mate δ) :
    Module34.Pairing u (R.image f) (imagePartner f R mate) (e δ) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hm,hi⟩ := h.1 x hx
    rw [imagePartner_apply f R mate hx]
    exact ⟨Finset.mem_image.mpr ⟨mate x,hm,rfl⟩,
      by rw [imagePartner_apply f R mate hm,hi]⟩
  · intro y hy hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [imagePartner_apply f R mate hx] at hn ⊢
    have hn' : mate x ≠ x := fun h' => hn (congrArg f h')
    rw [← map_sub,hval]
    exact he (h.2.1 x hx hn')
  · intro y hy z hz hne hnm
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    rw [imagePartner_apply f R mate hx] at hnm
    have ht₁ : t ≠ x := fun h' => hne (congrArg f h')
    have ht₂ : t ≠ mate x := fun h' => hnm (congrArg f h')
    rw [← map_sub,hval]
    exact he.monotone (h.2.2 x hx t ht ht₁ ht₂)

theorem image_fixed_card :
    ((R.image f).filter (fun y => imagePartner f R mate y = y)).card ≤
      (R.filter (fun x => mate x = x)).card := by
  classical
  have hs : (R.image f).filter (fun y => imagePartner f R mate y = y) ⊆
      (R.filter (fun x => mate x = x)).image f := by
    intro y hy
    obtain ⟨hyR,hyfix⟩ := Finset.mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hyR
    rw [imagePartner_apply f R mate hx] at hyfix
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,f.injective hyfix⟩,rfl⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

/-- The cluster assertion holds for all actual closed discs in the extension,
not merely for discs whose centres lie in the original field. -/
include he hval in
theorem image_odd_children (h : Module34.Pairing w R mate δ)
    (hfixed : (R.filter (fun x => mate x = x)).card ≤ 2)
    {P : Finset E} (hP : Module34.IsCluster u (R.image f) P)
    (children : Finset (Finset E))
    (hc : ∀ C ∈ children, Module34.IsChild u (R.image f) P C) :
    (children.filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  exact Module34.odd_children_bound u (R.image f) (imagePartner f R mate) (e δ)
    (image_pairing f w u R mate e he hval δ h)
    ((image_fixed_card f R mate).trans hfixed) hP children hc

end
end PaperIIClean.Module37
