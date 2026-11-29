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
