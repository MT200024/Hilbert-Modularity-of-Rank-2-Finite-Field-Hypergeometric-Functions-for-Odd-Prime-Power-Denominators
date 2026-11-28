import PaperIIClean.DicksonRootFamilies
import PaperIIClean.ClosedDiscParity
import Mathlib.Tactic

/-! Full branch polynomial, including the fixed root 2.
The root families are supplied by the previously verified cusp construction.
No assertion about the Jacobian or its reduction is made here. -/
namespace PaperIIClean.Module35
open Polynomial WithZero
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable (w : Valuation K ℤᵐ⁰) (p a : ℕ) (s : Bool) (z d : K)
local notation "v" => Module25.vnorm w p
local notation "Q" => Module31.cuspPolynomial (p^a) s d
local notation "B" => (2 / ((p : ℚ)-1))

def fullBranchPolynomial : K[X] := (X-C 2)*Q

variable (F : Module31.CuspRootFamily w p a s z d)

def branchRoots : Finset K := by
  classical
  exact insert 2 (Finset.univ.image F.roots)

/-- Exhaustion for the actual branch polynomial, not just its Dickson factor. -/
theorem full_branch_exhaustion (x : K) :
    (fullBranchPolynomial p a s d).eval x = 0 ↔ x ∈ branchRoots w p a s z d F := by
  classical
  unfold fullBranchPolynomial branchRoots
  rw [eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero,F.exhaust]
  simp [eq_comm]

/-- The fixed root contributes precisely one additional root when distinct. -/
theorem full_branch_card (ho : Odd (p^a)) (h2 : ∀ l, F.roots l ≠ 2) :
    (branchRoots w p a s z d F).card = p^a+1 := by
  classical
  unfold branchRoots
  have hnot : (2 : K) ∉ Finset.univ.image F.roots := by
    simp only [Finset.mem_image,Finset.mem_univ,true_and,not_exists]
    exact h2
  rw [Finset.card_insert_of_notMem hnot,Finset.card_image_of_injective _ F.injective,
    Finset.card_univ]
  simp only [Module31.RootLabel,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool]
  obtain ⟨k,hk⟩ := ho
  omega

theorem pair_depth_strict (i : Fin (p^a/2)) :
    B < v (F.roots (some (i,true))-F.roots (some (i,false))) := by
  rw [F.pair_depth]
  have h := F.deep (some (i,true))
  change B < v (F.roots (some (i,true))-Module31.centre s z i.val) at h
  rwa [F.twin_depth] at h

/-- Fixed root separation for both signs, with exact depths at the positive cusp. -/
theorem fixed_root_data [Fact (Nat.Prime p)] (hz : IsPrimitiveRoot z (p^a))
    (ho : Odd p) (hpv : WithZero.log (w (p : K)) ≠ 0) :
    (∀ l, F.roots l ≠ 2) ∧
    (s = false → ∀ l, w (F.roots l-2) = 1) ∧
    (s = true → v (F.roots none-2) = v d-2*(a : ℚ) ∧
      ∀ i : Fin (p^a/2), ∀ b : Bool,
        v (F.roots (some (i,b))-2) = Module31.centreDepth w p z i.val) := by
  cases s
  · exact ⟨fun l => (Module31.fixed_root_negative w p a hz ho hpv F l).1,
      fun _ l => (Module31.fixed_root_negative w p a hz ho hpv F l).2,
      fun h => by cases h⟩
  · obtain ⟨h0,hd,ht⟩ := Module31.fixed_root_positive w p a hz ho hpv F
    refine ⟨?_,fun h => by cases h,fun _ => ⟨hd,fun i b => (ht i b).2⟩⟩
    intro l
    cases l with
    | none => exact h0
    | some l => exact (ht l.1 l.2).1

end
end PaperIIClean.Module35
