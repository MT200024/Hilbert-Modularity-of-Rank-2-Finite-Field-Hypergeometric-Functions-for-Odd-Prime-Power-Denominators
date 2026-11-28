import PaperIIClean.TwinClusterParity
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

/-! Actual closed valuation discs and the two-odd-child bound.
The multiplicative convention reverses the additive depth comparison.
The ambient field may be an algebraic closure with an extending valuation.
The pairing hypotheses describe the manuscript's separated twin partition. -/
namespace PaperIIClean.Module34
open scoped BigOperators
noncomputable section

section FinitePairing
variable {A : Type*} [DecidableEq A]

/-- A fixed-point-free involution of a finite set forces even cardinality. -/
theorem even_of_pairing (S : Finset A) (f : A → A)
    (h : ∀ x ∈ S, f x ∈ S ∧ f (f x) = x ∧ f x ≠ x) :
    S.card % 2 = 0 := by
  classical
  revert h
  refine Finset.strongInductionOn S ?_
  intro S ih h
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hfx,hff,hne⟩ := h x hx
    let T := (S.erase x).erase (f x)
    have hfx' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne,hfx⟩
    have hsub : T ⊆ S := by
      intro y hy
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
    have hneq : T ≠ S := by
      intro he
      have hxt : x ∈ T := he.symm ▸ hx
      simp [T] at hxt
    have hlt : T ⊂ S := lt_of_le_of_ne hsub hneq
    have hp : ∀ y ∈ T, f y ∈ T ∧ f (f y) = y ∧ f y ≠ y := by
      intro y hy
      obtain ⟨hyf,hy'⟩ := Finset.mem_erase.mp hy
      obtain ⟨hyx,hyS⟩ := Finset.mem_erase.mp hy'
      obtain ⟨hfy,hffy,hnfy⟩ := h y hyS
      have hfyx : f y ≠ x := by
        intro he
        apply hyf
        rw [← hffy,he]
      have hfyfx : f y ≠ f x := by
        intro he
        apply hyx
        rw [← hffy,he,hff]
      exact ⟨Finset.mem_erase.mpr ⟨hfyfx,Finset.mem_erase.mpr ⟨hfyx,hfy⟩⟩,hffy,hnfy⟩
    have heven := ih T hlt hp
    have hc₁ := Finset.card_erase_add_one hx
    have hc₂ := Finset.card_erase_add_one hfx'
    change T.card + 1 = (S.erase x).card at hc₂
    omega
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hzero]

end FinitePairing

section Discs
variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
variable [DecidableEq E] (w : Valuation E Γ)

/-- Nonempty intersection of a finite root set with a closed valuation disc. -/
def IsCluster (R S : Finset E) : Prop :=
  S.Nonempty ∧ ∃ c : E, ∃ r : Γ, ∀ x : E,
    x ∈ S ↔ x ∈ R ∧ w (x-c) ≤ r

def IsChild (R P C : Finset E) : Prop :=
  IsCluster w R C ∧ C ⊂ P ∧
    ∀ U : Finset E, IsCluster w R U → C ⊆ U → U ⊆ P → U = C ∨ U = P

theorem cluster_subset {R S : Finset E} (h : IsCluster w R S) : S ⊆ R := by
  obtain ⟨_,c,r,hr⟩ := h
  exact fun x hx => ((hr x).mp hx).1

theorem disc_pair_bound (c x y : E) (r : Γ)
    (hx : w (x-c) ≤ r) (hy : w (y-c) ≤ r) : w (x-y) ≤ r := by
  rw [show x-y = (x-c)-(y-c) by ring]
  exact w.map_sub_le hx hy

theorem disc_move (c x y : E) (r : Γ)
    (hx : w (x-c) ≤ r) (hy : w (y-x) ≤ r) : w (y-c) ≤ r := by
  rw [show y-c = (y-x)+(x-c) by ring]
  exact w.map_add_le hy hx

theorem clusters_nested {R S T : Finset E}
    (hS : IsCluster w R S) (hT : IsCluster w R T) {x : E}
    (hxS : x ∈ S) (hxT : x ∈ T) : S ⊆ T ∨ T ⊆ S := by
  obtain ⟨_,c,r,hr⟩ := hS
  obtain ⟨_,d,t,ht⟩ := hT
  have hx1 := ((hr x).mp hxS).2
  have hx2 := ((ht x).mp hxT).2
  rcases le_total r t with hrt | htr
  · left
    intro y hy
    obtain ⟨hyR,hyc⟩ := (hr y).mp hy
    exact (ht y).mpr ⟨hyR,disc_move w d x y t hx2
      ((disc_pair_bound w c y x r hyc hx1).trans hrt)⟩
  · right
    intro y hy
    obtain ⟨hyR,hyd⟩ := (ht y).mp hy
    exact (hr y).mpr ⟨hyR,disc_move w c x y r hx1
      ((disc_pair_bound w d y x t hyd hx2).trans htr)⟩

theorem distinct_children_disjoint {R P C D : Finset E}
    (hC : IsChild w R P C) (hD : IsChild w R P D)
    (hne : C ≠ D) : Disjoint C D := by
  apply Finset.disjoint_left.mpr
  intro x hxC hxD
  rcases clusters_nested w hC.1 hD.1 hxC hxD with hCD | hDC
  · rcases hC.2.2 D hD.1 hCD (le_of_lt hD.2.1) with h | h
    · exact hne h.symm
    · exact (ne_of_lt hD.2.1) h
  · rcases hD.2.2 C hC.1 hDC (le_of_lt hC.2.1) with h | h
    · exact hne h
    · exact (ne_of_lt hC.2.1) h

variable (R : Finset E) (mate : E → E) (δ : Γ)

/-- Each element has its partner in the root set; fixed points are singletons. -/
def Pairing : Prop :=
  (∀ x ∈ R, mate x ∈ R ∧ mate (mate x) = x) ∧
  (∀ x ∈ R, mate x ≠ x → w (mate x-x) < δ) ∧
  (∀ x ∈ R, ∀ y ∈ R, y ≠ x → y ≠ mate x → δ ≤ w (y-x))

theorem twin_is_cluster (h : Pairing w R mate δ) {x : E}
    (hx : x ∈ R) (hne : mate x ≠ x) : IsCluster w R {x,mate x} := by
  refine ⟨⟨x,by simp⟩,x,w (mate x-x),?_⟩
  intro y
  constructor
  · intro hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨hx,by simp⟩
    · exact ⟨(h.1 x hx).1,le_rfl⟩
  · rintro ⟨hyR,hy⟩
    by_contra hn
    have hyx : y ≠ x := by intro he; exact hn (by simp [he])
    have hym : y ≠ mate x := by intro he; exact hn (by simp [he])
    exact (not_lt_of_ge ((h.2.2 x hx y hyR hyx hym).trans hy)) (h.2.1 x hx hne)

theorem large_cluster_contains_mate (h : Pairing w R mate δ)
    {S : Finset E} (hS : IsCluster w R S) (hcard : 2 < S.card)
    {x : E} (hx : x ∈ S) : mate x ∈ S := by
  by_cases he : mate x = x
  · simpa [he] using hx
  have hxR := cluster_subset w hS hx
  obtain ⟨_,c,r,hr⟩ := hS
  obtain ⟨y,hy,hyn⟩ : ∃ y ∈ S, y ∉ ({x,mate x} : Finset E) := by
    by_contra! hn
    have hc := Finset.card_le_card (show S ⊆ ({x,mate x} : Finset E) from hn)
    have hc' : ({x,mate x} : Finset E).card = 2 := by simp [he,Ne.symm he]
    omega
  have hyx : y ≠ x := by intro h'; exact hyn (by simp [h'])
  have hym : y ≠ mate x := by intro h'; exact hyn (by simp [h'])
  obtain ⟨hyR,hyc⟩ := (hr y).mp hy
  have hxc := ((hr x).mp hx).2
  have hδ : δ ≤ r :=
    (h.2.2 x hxR y hyR hyx hym).trans (disc_pair_bound w c y x r hyc hxc)
  exact (hr _).mpr ⟨(h.1 x hxR).1,
    disc_move w c x (mate x) r hxc ((h.2.1 x hxR he).le.trans hδ)⟩

theorem child_contains_mate (h : Pairing w R mate δ)
    {P C : Finset E} (hP : IsCluster w R P) (hcard : 2 < P.card)
    (hC : IsChild w R P C) {x : E} (hx : x ∈ C) : mate x ∈ C := by
  by_cases he : mate x = x
  · simpa [he] using hx
  have hxP := (le_of_lt hC.2.1) hx
  have hxR := cluster_subset w hP hxP
  let T : Finset E := {x,mate x}
  have hT : IsCluster w R T := twin_is_cluster w R mate δ h hxR he
  have hmP := large_cluster_contains_mate w R mate δ h hP hcard hxP
  have hTP : T ⊆ P := by
    intro y hy
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hxP
    · exact hmP
  have hTc : T.card = 2 := by simp [T,he,Ne.symm he]
  have hTne : T ≠ P := by intro hh; rw [hh] at hTc; omega
  have hxT : x ∈ T := by simp [T]
  have hCsub := clusters_nested w hC.1 hT hx hxT
  have hTC : T ⊆ C :=
    Module11.maximal_child_contains_twin (IsCluster w R) P C T hT hTP hTne hCsub hC.2.2
  exact hTC (by simp [T])

/-- The odd-child bound of the manuscript for actual disc clusters and a
separated twin/singleton partition, with no assumed child decomposition. -/
theorem odd_children_bound (h : Pairing w R mate δ)
    (hfixed : (R.filter (fun x => mate x = x)).card ≤ 2)
    {P : Finset E} (hP : IsCluster w R P)
    (children : Finset (Finset E)) (hc : ∀ C ∈ children, IsChild w R P C) :
    (children.filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  classical
  have hdis : ∀ B ∈ children, ∀ C ∈ children, B ≠ C → Disjoint B C :=
    fun B hB C hC hne => distinct_children_disjoint w (hc B hB) (hc C hC) hne
  by_cases hs : P.card ≤ 2
  · exact Module11.deep_odd_children_bound P children hs
      (fun C hC => le_of_lt (hc C hC).2.1) hdis
  · have hlarge : 2 < P.card := lt_of_not_ge hs
    apply Module11.odd_family_card_le_two _ (R.filter (fun x => mate x = x)) hfixed
    · intro B hB C hC hne
      exact hdis B (Finset.mem_filter.mp hB).1 C (Finset.mem_filter.mp hC).1 hne
    · intro C hC
      obtain ⟨hCm,hodd⟩ := Finset.mem_filter.mp hC
      by_contra! hn
      have heven : C.card % 2 = 0 := by
        apply even_of_pairing C mate
        intro x hx
        have hxR := cluster_subset w (hc C hCm).1 hx
        refine ⟨child_contains_mate w R mate δ h hP hlarge (hc C hCm) hx,
          (h.1 x hxR).2,?_⟩
        intro he
        exact hn x (Finset.mem_filter.mpr ⟨hxR,he⟩) hx
      omega

end Discs
end
end PaperIIClean.Module34
