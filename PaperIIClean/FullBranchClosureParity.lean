import PaperIIClean.AlgebraicClosureClusters

/-! The actual full branch polynomial and its complete cluster-child family
in an algebraic closure. This connects the arithmetic root construction
to the combinatorial condition in the manuscript's toric arguments.
It does not formalize the DDMM geometric criterion. -/
namespace PaperIIClean.Module41
open Polynomial WithZero
noncomputable section

section Children
variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
variable [DecidableEq E] (u : Valuation E Γ)

/-- Enumerate all maximal proper subclusters, rather than a selected family. -/
def allChildren (R P : Finset E) : Finset (Finset E) := by
  classical
  exact R.powerset.filter (Module34.IsChild u R P)

theorem mem_allChildren {R P C : Finset E} :
    C ∈ allChildren u R P ↔ Module34.IsChild u R P C := by
  classical
  unfold allChildren
  rw [Finset.mem_filter,Finset.mem_powerset]
  exact ⟨fun h => h.2,fun h => ⟨Module34.cluster_subset u h.1,h⟩⟩

end Children

section FullBranch
variable {K : Type*} [Field K] [CharZero K]
variable (w : Valuation K ℤᵐ⁰) (p a : ℕ) (s : Bool) (z d : K)
variable (F : Module31.CuspRootFamily w p a s z d)
local notation "E" => AlgebraicClosure K
local notation "f" => algebraMap K E
local notation "R" => Module35.branchRoots w p a s z d F
local notation "S" => (Finset.image f R)
local instance : DecidableEq K := Classical.decEq K
local instance : DecidableEq E := Classical.decEq E

/-- Under the established root-family and discrete valuation hypotheses,
all roots of the full mapped branch polynomial are exactly the image of
the finite root set. The extending valuation has the required bound
for every cluster and its entire set of maximal proper children. -/
theorem full_branch_closure_parity [Fact (Nat.Prime p)]
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    (hpv : WithZero.log (w (p : K)) ≠ 0) (hs : Function.Surjective w) :
    ∃ A : ValuationSubring E,
      w.IsEquiv (A.valuation.comap f) ∧
      (∀ x : E, ((Module35.fullBranchPolynomial p a s d).map f).eval x = 0 ↔ x ∈ S) ∧
      (S).card = p^a+1 ∧
      ∀ P : Finset E, Module34.IsCluster A.valuation S P →
        ((allChildren A.valuation S P).filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  classical
  have h2 := (Module35.fixed_root_data w p a s z d F hz ho hpv).1
  have hp := Module36.full_branch_pairing w p a s z d F hz ho hpv
  obtain ⟨A,hA,hbound⟩ := Module39.algebraic_closure_cluster_bound w hs R
    (Module36.branchPartner w p a s z d F)
    (Module36.thresholdRadius w p (2/((p : ℚ)-1))) hp.1 hp.2
  refine ⟨A,hA,?_,?_,?_⟩
  · intro x
    rw [Module35.full_branch_extension_exhaustion w p a s z d F f ho.pow h2,
      Finset.mem_image]
  · rw [Finset.card_image_of_injective _ (f).injective,
      Module35.full_branch_card w p a s z d F ho.pow h2]
  · intro P hP
    exact hbound P hP _ (fun C hC => (mem_allChildren A.valuation).mp hC)

end FullBranch
end
end PaperIIClean.Module41


/-! The cluster picture depends only on the valuation preorder, not on
the choice of value group or scaling. Equivalence of the prescribed
algebraic-closure valuation with the constructed extension remains a
separate obligation. -/
namespace PaperIIClean.Module47
noncomputable section

variable {E Γ Δ : Type*} [Field E]
variable [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
variable [DecidableEq E]
variable (u : Valuation E Γ) (v : Valuation E Δ)

/-- A nonempty finite disc intersection has a radius attained by one
of its members, so equivalent valuations give the same cluster even
when the original radius lies outside the second value group. -/
theorem cluster_of_equiv (h : u.IsEquiv v) {R S : Finset E}
    (hS : Module34.IsCluster u R S) : Module34.IsCluster v R S := by
  classical
  obtain ⟨hne, c, r, hr⟩ := hS
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image S (fun x => u (x-c)) hne
  have hyr : u (y-c) ≤ r := ((hr y).mp hy).2
  refine ⟨hne, c, v (y-c), ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨((hr x).mp hx).1, h.le_iff_le.mp (hmax x hx)⟩
  · rintro ⟨hx, hv⟩
    exact (hr x).mpr ⟨hx, (h.le_iff_le.mpr hv).trans hyr⟩

theorem cluster_iff_equiv (h : u.IsEquiv v) (R S : Finset E) :
    Module34.IsCluster u R S ↔ Module34.IsCluster v R S :=
  ⟨cluster_of_equiv u v h, cluster_of_equiv v u h.symm⟩

/-- Maximal proper subclusters are invariant under equivalent valuations. -/
theorem child_of_equiv (h : u.IsEquiv v) {R P C : Finset E}
    (hc : Module34.IsChild u R P C) : Module34.IsChild v R P C := by
  refine ⟨cluster_of_equiv u v h hc.1, hc.2.1, ?_⟩
  intro U hU hCU hUP
  exact hc.2.2 U (cluster_of_equiv v u h.symm hU) hCU hUP

theorem child_iff_equiv (h : u.IsEquiv v) (R P C : Finset E) :
    Module34.IsChild u R P C ↔ Module34.IsChild v R P C :=
  ⟨child_of_equiv u v h, child_of_equiv v u h.symm⟩

/-- The actual enumeration of all children is unchanged, not merely its
cardinality. -/
theorem allChildren_eq_of_equiv (h : u.IsEquiv v) (R P : Finset E) :
    Module41.allChildren u R P = Module41.allChildren v R P := by
  ext C
  rw [Module41.mem_allChildren, Module41.mem_allChildren]
  exact child_iff_equiv u v h R P C

/-- Transport the manuscript's arithmetic parity bound to any equivalent
valuation on the same field. This is not the DDMM reduction criterion. -/
theorem odd_children_bound_of_equiv (h : u.IsEquiv v) (R : Finset E)
    (hb : ∀ P : Finset E, Module34.IsCluster u R P →
      ((Module41.allChildren u R P).filter (fun C => C.card % 2 = 1)).card ≤ 2) :
    ∀ P : Finset E, Module34.IsCluster v R P →
      ((Module41.allChildren v R P).filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  intro P hP
  rw [← allChildren_eq_of_equiv u v h R P]
  exact hb P (cluster_of_equiv v u h.symm hP)

end
end PaperIIClean.Module47

#print axioms PaperIIClean.Module47.cluster_of_equiv
#print axioms PaperIIClean.Module47.cluster_iff_equiv
#print axioms PaperIIClean.Module47.child_of_equiv
#print axioms PaperIIClean.Module47.child_iff_equiv
#print axioms PaperIIClean.Module47.allChildren_eq_of_equiv
#print axioms PaperIIClean.Module47.odd_children_bound_of_equiv

/-! Statement-level form of lem:pair-cluster-parity (LaTeX 2254).
The twin partition is expressed by its partner involution; fixed points
are singleton blocks. The multiplicative valuation reverses the additive
depth comparisons in the manuscript. The conclusion concerns every
maximal proper child, not an arbitrarily selected list. -/
namespace PaperIIClean.Manuscript.PairClusterParity
noncomputable section
variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
variable [DecidableEq E] (w : Valuation E Γ)

theorem pair_cluster_parity (R : Finset E) (mate : E → E) (δ : Γ)
    (hpair : Module34.Pairing w R mate δ)
    (hfixed : (R.filter (fun x => mate x = x)).card ≤ 2) :
    ∀ P : Finset E, Module34.IsCluster w R P →
      ((Module41.allChildren w R P).filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  intro P hP
  exact Module34.odd_children_bound w R mate δ hpair hfixed hP _
    (fun C hC => (Module41.mem_allChildren w).mp hC)

end
end PaperIIClean.Manuscript.PairClusterParity
#print axioms PaperIIClean.Manuscript.PairClusterParity.pair_cluster_parity

/-! Manuscript partition formulation: labels describe the disjoint blocks.
Construct the partner involution rather than assuming it. A singleton
block contributes exactly one root to the singleton-root count. -/
namespace PaperIIClean.Manuscript.PairClusterParity
noncomputable section
variable {E Γ I : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
variable [DecidableEq E] [DecidableEq I] (w : Valuation E Γ)

theorem pair_cluster_parity_of_partition (R : Finset E) (block : E → I) (δ : Γ)
    (hsize : ∀ x ∈ R, (R.filter (fun y => block y = block x)).card ≤ 2)
    (hsingle : (R.filter (fun x => (R.filter (fun y => block y = block x)).card = 1)).card ≤ 2)
    (hnear : ∀ x ∈ R, ∀ y ∈ R, y ≠ x → block y = block x → w (y-x) < δ)
    (hfar : ∀ x ∈ R, ∀ y ∈ R, block y ≠ block x → δ ≤ w (y-x)) :
    ∀ P : Finset E, Module34.IsCluster w R P →
      ((Module41.allChildren w R P).filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  classical
  let other (x y : E) : Prop := y ∈ R ∧ y ≠ x ∧ block y = block x
  have unique_other (x : E) (hx : x ∈ R) (y z : E)
      (hy : other x y) (hz : other x z) : y = z := by
    by_contra hyz
    have hsub : ({x,y,z} : Finset E) ⊆ R.filter (fun t => block t = block x) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx,rfl⟩
      · exact Finset.mem_filter.mpr ⟨hy.1,hy.2.2⟩
      · exact Finset.mem_filter.mpr ⟨hz.1,hz.2.2⟩
    have hcard : ({x,y,z} : Finset E).card = 3 := by
      simp [hy.2.1, hz.2.1, Ne.symm hy.2.1, Ne.symm hz.2.1, hyz]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    have hb := hsize x hx
    omega
  let mate (x : E) : E := if h : ∃ y, other x y then Classical.choose h else x
  have chosen (x : E) (h : ∃ y, other x y) : other x (mate x) := by
    simp only [mate, dif_pos h]
    exact Classical.choose_spec h
  have mate_eq (x : E) (hx : x ∈ R) (y : E) (hy : other x y) : mate x = y :=
    unique_other x hx (mate x) y (chosen x ⟨y,hy⟩) hy
  have no_other (x : E) (h : ¬ ∃ y, other x y) : mate x = x := by
    simp [mate,h]
  have hp : Module34.Pairing w R mate δ := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      by_cases h : ∃ y, other x y
      · have hy := chosen x h
        exact ⟨hy.1, mate_eq (mate x) hy.1 x ⟨hx,Ne.symm hy.2.1,hy.2.2.symm⟩⟩
      · have he := no_other x h
        exact ⟨he.symm ▸ hx,by rw [he,he]⟩
    · intro x hx hn
      have h : ∃ y, other x y := by
        by_contra h
        exact hn (no_other x h)
      have hy := chosen x h
      exact hnear x hx (mate x) hy.1 hy.2.1 hy.2.2
    · intro x hx y hy hne hnm
      apply hfar x hx y hy
      intro he
      exact hnm (mate_eq x hx y ⟨hy,hne,he⟩).symm
  have hfixed : (R.filter (fun x => mate x = x)).card ≤ 2 := by
    apply le_trans (Finset.card_le_card ?_) hsingle
    intro x hx
    obtain ⟨hxR,he⟩ := Finset.mem_filter.mp hx
    have hn : ¬ ∃ y, other x y := by
      rintro ⟨y,hy⟩
      exact hy.2.1 ((mate_eq x hxR y hy).symm.trans he)
    have hfiber : R.filter (fun y => block y = block x) = {x} := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hne
        exact hn ⟨y,hy.1,hne,hy.2⟩
      · rintro rfl
        exact ⟨hxR,rfl⟩
    exact Finset.mem_filter.mpr ⟨hxR,by rw [hfiber]; simp⟩
  exact pair_cluster_parity w R mate δ hp hfixed

end
end PaperIIClean.Manuscript.PairClusterParity
#print axioms PaperIIClean.Manuscript.PairClusterParity.pair_cluster_parity_of_partition

/-! def:input-clusters. Complete the combinatorial definitions on the
actual finite root set and valuation. Multiplicative depth is the
maximum distance, corresponding to minimum additive valuation.
The chosen algebraic-closure valuation still has to be identified. -/
namespace PaperIIClean.Manuscript.ClusterDefinition
noncomputable section
variable {E Γ : Type*} [Field E] [DecidableEq E]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ)

def isUberEven (R S : Finset E) : Prop :=
  Module34.IsCluster w R S ∧ S.card % 2 = 0 ∧
    ∀ C ∈ Module41.allChildren w R S, C.card % 2 = 0

def isTwin (R S : Finset E) : Prop :=
  Module34.IsCluster w R S ∧ S.card = 2

def pairDistances (S : Finset E) : Finset (E × E) :=
  (S.product S).filter (fun xy => xy.1 ≠ xy.2)

/-- Multiplicative radius corresponding to the manuscript depth. -/
def depthRadius (S : Finset E) : Γ :=
  (pairDistances S).sup (fun xy => w (xy.1-xy.2))

theorem depthRadius_le_iff (S : Finset E) (r : Γ) :
    depthRadius w S ≤ r ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → w (x-y) ≤ r := by
  unfold depthRadius
  rw [Finset.sup_le_iff]
  constructor
  · intro h x hx y hy hxy
    exact h (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩)
  · intro h xy hxy
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    exact h xy.1 hx xy.2 hy hn

theorem uberEven_iff_children (R S : Finset E) :
    isUberEven w R S ↔ Module34.IsCluster w R S ∧ S.card % 2 = 0 ∧
      ∀ C : Finset E, Module34.IsChild w R S C → C.card % 2 = 0 := by
  constructor
  · rintro ⟨hS,he,hC⟩
    exact ⟨hS,he,fun C hc => hC C ((Module41.mem_allChildren w).mpr hc)⟩
  · rintro ⟨hS,he,hC⟩
    exact ⟨hS,he,fun C hc => hC C ((Module41.mem_allChildren w).mp hc)⟩

end
end PaperIIClean.Manuscript.ClusterDefinition
#print axioms PaperIIClean.Manuscript.ClusterDefinition.depthRadius_le_iff
#print axioms PaperIIClean.Manuscript.ClusterDefinition.uberEven_iff_children


/-! Definition def:input-clusters in the additive convention.
For a cluster of at least two roots its depth is an attained minimum
of the additive orders of the differences. -/
namespace PaperIIClean.Manuscript.ClusterDefinition
open Polynomial WithZero
noncomputable section
variable {E : Type*} [Field E] [DecidableEq E]
variable (u : Valuation E ℚᵐ⁰)

/-- Additive depth; used only on sets of cardinality at least two. -/
def additiveDepth (S : Finset E) : ℚ :=
  -WithZero.log (depthRadius u S)

/-- The radius is attained on a pair of distinct roots. -/
theorem depthRadius_attained (S : Finset E) (hS : 1 < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ depthRadius u S = u (x-y) := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hS
  have hne : (pairDistances S).Nonempty :=
    ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩
  obtain ⟨xy,hxy',hmax⟩ :=
    Finset.exists_max_image (pairDistances S) (fun t => u (t.1-t.2)) hne
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hxy'
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
  have hle : depthRadius u S ≤ u (xy.1-xy.2) :=
    (depthRadius_le_iff u S _).mpr (fun a ha b hb hab =>
      hmax (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩))
  have hge : u (xy.1-xy.2) ≤ depthRadius u S :=
    (depthRadius_le_iff u S _).mp le_rfl xy.1 h1 xy.2 h2 hn
  exact ⟨xy.1,h1,xy.2,h2,hn,le_antisymm hle hge⟩

/-- Exact minimum characterization in the manuscript's additive
notation. All differences are nonzero, so their logarithms are defined
without assigning a finite order to zero. -/
theorem additiveDepth_is_min (S : Finset E) (hS : 1 < S.card) :
    (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      additiveDepth u S = -WithZero.log (u (x-y))) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      additiveDepth u S ≤ -WithZero.log (u (x-y))) := by
  obtain ⟨x,hx,y,hy,hne,he⟩ := depthRadius_attained u S hS
  have hr : depthRadius u S ≠ 0 := by
    rw [he]
    exact u.ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  constructor
  · exact ⟨x,hx,y,hy,hne,by rw [additiveDepth,he]⟩
  · intro a ha b hb hab
    have hv : u (a-b) ≠ 0 := u.ne_zero_iff.mpr (sub_ne_zero.mpr hab)
    have hle := (depthRadius_le_iff u S _).mp le_rfl a ha b hb hab
    exact neg_le_neg ((WithZero.log_le_log hv hr).mpr hle)

/-- The actual distinct roots in an extension field of a nonzero
polynomial, rather than an arbitrary list of putative roots. -/
def polynomialRootSet {K : Type*} [Field K] (f : K →+* E) (P : K[X]) :
    Finset E := (P.map f).roots.toFinset

theorem mem_polynomialRootSet {K : Type*} [Field K] (f : K →+* E)
    (P : K[X]) (hP : P ≠ 0) (x : E) :
    x ∈ polynomialRootSet f P ↔ (P.map f).eval x = 0 := by
  rw [polynomialRootSet,Multiset.mem_toFinset,mem_roots (Polynomial.map_ne_zero hP),IsRoot.def]

end
end PaperIIClean.Manuscript.ClusterDefinition

#print axioms PaperIIClean.Manuscript.ClusterDefinition.depthRadius_attained
#print axioms PaperIIClean.Manuscript.ClusterDefinition.additiveDepth_is_min
#print axioms PaperIIClean.Manuscript.ClusterDefinition.mem_polynomialRootSet
