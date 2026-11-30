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
