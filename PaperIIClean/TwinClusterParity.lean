
import Mathlib.Tactic

/-!
Paper II, authoritative manuscript uploaded 2026-11-24.
Labels: def:input-clusters, lem:pair-cluster-parity, thm:deep-toric,
prop:ternary-twins, thm:ternary-toric.

Abstract ultrametric separation and finite combinatorial parity.
The distance axioms, actual cluster realization and the block decomposition
of shallow children are explicit hypotheses, not added axioms.
No geometric toric reduction or root existence is asserted here.
-/

namespace PaperIIClean.Module11

section Separation

variable {A V : Type*} [LinearOrder V]

/-- A perturbation of strictly higher valuation preserves a distance. -/
theorem strict_perturbation (d : A → A → V)
    (hsym : ∀ x y, d x y = d y x)
    (hu : ∀ x y z, min (d x y) (d y z) ≤ d x z)
    (x y r : A) (h : d x y < d x r) : d r y = d x y := by
  have hr : d x y < d r x := by
    rw [hsym r x]
    exact h
  have hlo : d x y ≤ d r y := by
    calc
      d x y = min (d r x) (d x y) := (min_eq_right (le_of_lt hr)).symm
      _ ≤ d r y := hu r x y
  apply le_antisymm _ hlo
  by_contra hn
  have hh : d x y < d r y := lt_of_not_ge hn
  have hlt : d x y < min (d x r) (d r y) := lt_min h hh
  exact (not_lt_of_ge (hu x r y)) hlt

/-- Distances between separated centres survive two deeper perturbations. -/
theorem two_perturbations (d : A → A → V)
    (hsym : ∀ x y, d x y = d y x)
    (hu : ∀ x y z, min (d x y) (d y z) ≤ d x z)
    (c c' r r' : A) (delta : V) (hc : d c c' ≤ delta)
    (hr : delta < d c r) (hr' : delta < d c' r') :
    d r r' = d c c' := by
  have h1 := strict_perturbation d hsym hu c c' r (lt_of_le_of_lt hc hr)
  have h2 : d c' r = d c c' := by rw [hsym c' r, h1]
  have h3 : d c' r < d c' r' := by
    rw [h2]
    exact lt_of_le_of_lt hc hr'
  calc
    d r r' = d r' r := hsym r r'
    _ = d c' r := strict_perturbation d hsym hu c' r r' h3
    _ = d c c' := h2

/-- Discs strictly deeper than the separation of their centres are disjoint. -/
theorem separated_discs (d : A → A → V)
    (hsym : ∀ x y, d x y = d y x)
    (hu : ∀ x y z, min (d x y) (d y z) ≤ d x z)
    (c c' z : A) (delta : V) (hc : d c c' ≤ delta)
    (hz : delta < d c z) (hz' : delta < d c' z) : False := by
  have hz'' : delta < d z c' := by
    rw [hsym z c']
    exact hz'
  have ht : delta < min (d c z) (d z c') := lt_min hz hz''
  exact (not_lt_of_ge hc) (lt_of_lt_of_le ht (hu c z c'))

/-- A disc of shallow depth containing one root of a deeper twin contains both. -/
theorem shallow_disc_contains_twin (d : A → A → V)
    (hu : ∀ x y z, min (d x y) (d y z) ≤ d x z)
    (o x y : A) (t delta : V) (ht : t ≤ delta)
    (hx : t ≤ d o x) (hxy : delta < d x y) : t ≤ d o y := by
  exact le_trans (le_min hx (le_trans ht (le_of_lt hxy))) (hu o x y)

/-- A deep cluster cannot meet two different separated blocks. -/
theorem deep_cluster_one_block {I : Type*} (d : A → A → V)
    (block : A → I) (S : Set A) (r : A) (hr : r ∈ S) (delta : V)
    (hcross : ∀ x y, block x ≠ block y → d x y ≤ delta)
    (hdepth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → delta < d x y) :
    ∀ x ∈ S, block x = block r := by
  intro x hx
  by_contra hn
  have hne : x ≠ r := by
    intro he
    exact hn (congrArg block he)
  exact (not_lt_of_ge (hcross x r hn)) (hdepth x hx r hr hne)

end Separation

section FiniteClusters

variable {A : Type*} [DecidableEq A]


omit [DecidableEq A] in
/-- A maximal proper child cannot cut a proper twin into singleton parts,
provided intersecting clusters are nested. -/
theorem maximal_child_contains_twin (isCluster : Finset A → Prop)
    (P C T : Finset A) (hT : isCluster T) (hTP : T ⊆ P)
    (hne : T ≠ P) (hnested : C ⊆ T ∨ T ⊆ C)
    (hmax : ∀ U : Finset A, isCluster U → C ⊆ U → U ⊆ P →
      U = C ∨ U = P) : T ⊆ C := by
  rcases hnested with hCT | hTC
  · rcases hmax T hT hCT hTP with he | he
    · simp [he]
    · exact False.elim (hne he)
  · exact hTC


/-- Union of a finite list of blocks. -/
def blockUnion : List (Finset A) → Finset A
  | [] => ∅
  | B :: L => B ∪ blockUnion L

/-- Each block is disjoint from all subsequent blocks. -/
def separatedBlocks : List (Finset A) → Prop
  | [] => True
  | B :: L => Disjoint B (blockUnion L) ∧ separatedBlocks L

/-- A disjoint union of twins has even cardinality, with exact count. -/
theorem twin_union_card (L : List (Finset A))
    (hsep : separatedBlocks L) (ht : ∀ B ∈ L, B.card = 2) :
    (blockUnion L).card = 2 * L.length := by
  induction L with
  | nil => simp [blockUnion]
  | cons B L ih =>
      change Disjoint B (blockUnion L) ∧ separatedBlocks L at hsep
      have hb : B.card = 2 := ht B (by simp)
      have ht' : ∀ C ∈ L, C.card = 2 := by
        intro C hC
        exact ht C (by simp [hC])
      change (B ∪ blockUnion L).card = 2 * (L.length + 1)
      rw [Finset.card_union_of_disjoint hsep.1, hb, ih hsep.2 ht']
      omega

/-- An odd union of disjoint twins and exceptional singletons meets the
exceptional root set. -/
theorem odd_child_meets_exception (C E E' : Finset A)
    (L : List (Finset A)) (hsep : separatedBlocks L)
    (ht : ∀ B ∈ L, B.card = 2) (hdis : Disjoint (blockUnion L) E')
    (hE : E' ⊆ E) (hC : C = blockUnion L ∪ E')
    (hodd : C.card % 2 = 1) : ∃ e ∈ E, e ∈ C := by
  have hcard : C.card = 2 * L.length + E'.card := by
    rw [hC, Finset.card_union_of_disjoint hdis, twin_union_card L hsep ht]
  have hp : 0 < E'.card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hp
  refine ⟨e, hE he, ?_⟩
  rw [hC]
  exact Finset.mem_union.mpr (Or.inr he)

/-- A finite set with no three distinct elements has at most two elements. -/
theorem card_le_two_of_no_three (S : Finset A)
    (hthree : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ≠ y → x ≠ z → y ≠ z → False) : S.card ≤ 2 := by
  classical
  by_cases ha : ∃ a, a ∈ S
  · obtain ⟨a, ha⟩ := ha
    by_cases hb : ∃ b, b ∈ S ∧ a ≠ b
    · obtain ⟨b, hb, hab⟩ := hb
      have hs : S ⊆ ({a, b} : Finset A) := by
        intro z hz
        by_cases hza : a = z
        · subst z
          simp
        by_cases hzb : b = z
        · subst z
          simp
        exact False.elim (hthree a ha b hb z hz hab hza hzb)
      have hh := Finset.card_le_card hs
      simpa [hab] using hh
    · have hs : S ⊆ ({a} : Finset A) := by
        intro z hz
        have he : a = z := by
          by_contra hn
          exact hb ⟨z, hz, hn⟩
        subst z
        simp
      have hh := Finset.card_le_card hs
      have hh' : S.card ≤ 1 := by simpa using hh
      omega
  · by_contra hn
    have hp : 0 < S.card := by omega
    obtain ⟨a, ha'⟩ := Finset.card_pos.mp hp
    exact ha ⟨a, ha'⟩

/-- A disjoint family of sets, each meeting at most two designated roots
collectively, has cardinality at most two. -/
theorem odd_family_card_le_two (children : Finset (Finset A)) (E : Finset A)
    (hE : E.card ≤ 2)
    (hpair : ∀ B ∈ children, ∀ C ∈ children, B ≠ C → Disjoint B C)
    (hmeet : ∀ C ∈ children, ∃ e ∈ E, e ∈ C) : children.card ≤ 2 := by
  apply card_le_two_of_no_three
  intro B hB C hC D hD hBC hBD hCD
  obtain ⟨b, hbE, hbB⟩ := hmeet B hB
  obtain ⟨c, hcE, hcC⟩ := hmeet C hC
  obtain ⟨d, hdE, hdD⟩ := hmeet D hD
  have hbc : b ≠ c := by
    intro he
    subst c
    exact (Finset.disjoint_left.mp (hpair B hB C hC hBC)) hbB hcC
  have hbd : b ≠ d := by
    intro he
    subst d
    exact (Finset.disjoint_left.mp (hpair B hB D hD hBD)) hbB hdD
  have hcd : c ≠ d := by
    intro he
    subst d
    exact (Finset.disjoint_left.mp (hpair C hC D hD hCD)) hcC hdD
  have hs : ({b, c, d} : Finset A) ⊆ E := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hbE
    · exact hcE
    · exact hdE
  have hc3 : ({b, c, d} : Finset A).card = 3 := by
    simp [hbc, hbd, hcd]
  have hh := Finset.card_le_card hs
  omega

/-- Deep clusters of size at most two have at most two odd children. -/
theorem deep_odd_children_bound (P : Finset A) (children : Finset (Finset A))
    (hP : P.card ≤ 2) (hsub : ∀ C ∈ children, C ⊆ P)
    (hpair : ∀ B ∈ children, ∀ C ∈ children, B ≠ C → Disjoint B C) :
    (children.filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  apply odd_family_card_le_two _ P hP
  · intro B hB C hC hne
    exact hpair B (Finset.mem_filter.mp hB).1 C (Finset.mem_filter.mp hC).1 hne
  · intro C hC
    have ho := (Finset.mem_filter.mp hC).2
    have hp : 0 < C.card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hp
    exact ⟨e, hsub C (Finset.mem_filter.mp hC).1 he, he⟩

/-- Shallow children decomposed into whole twins and exceptional roots
satisfy the two-odd-child bound of the manuscript. -/
theorem shallow_odd_children_bound (children : Finset (Finset A)) (E : Finset A)
    (hE : E.card ≤ 2)
    (hpair : ∀ B ∈ children, ∀ C ∈ children, B ≠ C → Disjoint B C)
    (hdecomp : ∀ C ∈ children, ∃ (L : List (Finset A)) (E' : Finset A),
      separatedBlocks L ∧ (∀ B ∈ L, B.card = 2) ∧
      Disjoint (blockUnion L) E' ∧ E' ⊆ E ∧ C = blockUnion L ∪ E') :
    (children.filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  apply odd_family_card_le_two _ E hE
  · intro B hB C hC hne
    exact hpair B (Finset.mem_filter.mp hB).1 C (Finset.mem_filter.mp hC).1 hne
  · intro C hC
    obtain ⟨L, E', hs, ht, hd, he, hc⟩ := hdecomp C (Finset.mem_filter.mp hC).1
    exact odd_child_meets_exception C E E' L hs ht hd he hc (Finset.mem_filter.mp hC).2

end FiniteClusters

end PaperIIClean.Module11

#print axioms PaperIIClean.Module11.strict_perturbation
#print axioms PaperIIClean.Module11.two_perturbations
#print axioms PaperIIClean.Module11.separated_discs
#print axioms PaperIIClean.Module11.shallow_disc_contains_twin
#print axioms PaperIIClean.Module11.deep_cluster_one_block
#print axioms PaperIIClean.Module11.maximal_child_contains_twin
#print axioms PaperIIClean.Module11.twin_union_card
#print axioms PaperIIClean.Module11.odd_child_meets_exception
#print axioms PaperIIClean.Module11.card_le_two_of_no_three
#print axioms PaperIIClean.Module11.odd_family_card_le_two
#print axioms PaperIIClean.Module11.deep_odd_children_bound
#print axioms PaperIIClean.Module11.shallow_odd_children_bound

/-! Module 54: combinatorial comparison of the two DDMM criteria
in the even-degree case. Here c records the number of odd children
of each non-singleton cluster. The incidence identity is explicit:
every odd internal node and every singleton is counted once, since
the root has even cardinality. This is not the geometric theorem
identifying toric rank of a Jacobian with a cluster count. -/
namespace PaperIIClean.Module54
open scoped BigOperators

def evenActive (c : ℕ) : ℕ := if c % 2 = 0 ∧ c ≠ 0 then 1 else 0

theorem oddChild_lower_bound (c : ℕ) : 2 * evenActive c + c % 2 ≤ c := by
  unfold evenActive
  split
  · rename_i h
    omega
  · omega

theorem oddChild_eq_baseline_iff (c : ℕ) :
    2 * evenActive c + c % 2 = c ↔ c ≤ 2 := by
  unfold evenActive
  split
  · rename_i h
    omega
  · rename_i h
    omega

/-- Counting odd children forces the predicted maximal toric rank
precisely when no internal cluster has more than two odd children.
The left hand side is one plus the even-degree combinatorial toric
rank in DDMM; the incidence count is the rooted-tree input. -/
theorem even_degree_rank_criterion {I : Type*} (s : Finset I)
    (c : I → ℕ) (g : ℕ)
    (hinc : (∑ i ∈ s, c i) = 2*g+2 + ∑ i ∈ s, c i % 2) :
    (∑ i ∈ s, evenActive (c i)) = g+1 ↔ ∀ i ∈ s, c i ≤ 2 := by
  have hbase :
      (∑ i ∈ s, (2 * evenActive (c i) + c i % 2)) =
        2 * (∑ i ∈ s, evenActive (c i)) + ∑ i ∈ s, c i % 2 := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · intro h
    have he : (∑ i ∈ s, (2 * evenActive (c i) + c i % 2)) = ∑ i ∈ s, c i := by
      rw [hbase,h,hinc]
      omega
    have hh := (Finset.sum_eq_sum_iff_of_le
      (fun i (_ : i ∈ s) => oddChild_lower_bound (c i))).mp he
    intro i hi
    exact (oddChild_eq_baseline_iff (c i)).mp (hh i hi)
  · intro h
    have he : (∑ i ∈ s, (2 * evenActive (c i) + c i % 2)) = ∑ i ∈ s, c i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (oddChild_eq_baseline_iff (c i)).mpr (h i hi)
    rw [hbase,hinc] at he
    omega

end PaperIIClean.Module54
#print axioms PaperIIClean.Module54.even_degree_rank_criterion
