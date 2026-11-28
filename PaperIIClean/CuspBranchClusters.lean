import PaperIIClean.FullBranchPolynomial
import Mathlib.Algebra.Order.Floor.Ring

/-! The separated partition of the full Dickson branch polynomial and
the two-odd-child bound. The fixed branch root is paired with the simple
root only at the positive cusp. This is the root-set part of the proofs of
the manuscript's deep and ternary toric theorems, not the reduction
theorems about actual Jacobians. -/
namespace PaperIIClean.Module36
open Polynomial WithZero
noncomputable section

abbrev BranchLabel (m : ℕ) := Option (Module31.RootLabel m)

def branchMate {m : ℕ} (s : Bool) : BranchLabel m → BranchLabel m
  | none => if s then some none else none
  | some none => if s then none else some none
  | some (some (i,b)) => some (some (i,!b))

theorem branchMate_involutive {m : ℕ} (s : Bool) (i : BranchLabel m) :
    branchMate s (branchMate s i) = i := by
  cases s <;> rcases i with _ | (_ | ⟨i,b⟩) <;> simp [branchMate]

theorem same_block_eq_or_partner {m : ℕ} (s : Bool) (i j : Module31.RootLabel m)
    (h : Module31.rootBlock i = Module31.rootBlock j) :
    i = j ∨ some j = branchMate s (some i) := by
  rcases i with _ | ⟨i,b⟩ <;> rcases j with _ | ⟨j,c⟩
  · exact Or.inl rfl
  · simp [Module31.rootBlock] at h
  · simp [Module31.rootBlock] at h
  · have hij : i = j := by simpa [Module31.rootBlock] using h
    subst j
    cases b <;> cases c <;> simp [branchMate]

section Roots
variable {K : Type*} [Field K] [CharZero K]
variable (w : Valuation K ℤᵐ⁰) (p a : ℕ) (s : Bool) (z d : K)
variable (F : Module31.CuspRootFamily w p a s z d)
local notation "B" => (2/((p : ℚ)-1))
local notation "v" => Module25.vnorm w p
local notation "R" => Module35.branchRoots w p a s z d F
local notation "I" => BranchLabel (p^a/2)

def branchRoot : I → K
  | none => 2
  | some i => F.roots i

local notation "r" => branchRoot w p a s z d F

theorem branchRoot_injective (h2 : ∀ l, F.roots l ≠ 2) : Function.Injective r := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (h2 j h.symm).elim
  | some i =>
    cases j with
    | none => exact (h2 i h).elim
    | some j => exact congrArg some (F.injective h)

theorem branchRoot_mem (i : I) : r i ∈ R := by
  classical
  cases i with
  | none => simp [branchRoot,Module35.branchRoots]
  | some l => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)

theorem branchRoot_surjective_on (x : K) (hx : x ∈ R) : ∃ i : I, r i = x := by
  classical
  change x ∈ insert 2 (Finset.univ.image F.roots) at hx
  rcases Finset.mem_insert.mp hx with he | hm
  · exact ⟨none,he.symm⟩
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    exact ⟨some i,hi⟩

variable [Fact (Nat.Prime p)]
variable (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
variable (hpv : WithZero.log (w (p : K)) ≠ 0)

include hz ho hpv in
theorem fixed_cross_depth (l : Module31.RootLabel (p^a/2))
    (h : ¬(s = true ∧ l = none)) : v (F.roots l-2) ≤ B := by
  have hf := Module35.fixed_root_data w p a s z d F hz ho hpv
  cases s with
  | false =>
    change Module23.normalizedOrder (w (p : K)) (w (F.roots l-2)) ≤ B
    rw [Module24.normalized_unit w p (hf.2.1 rfl l)]
    exact (Module31.bound_positive (p := p)).le
  | true =>
    cases l with
    | none => exact (h ⟨rfl,rfl⟩).elim
    | some j =>
      rw [(hf.2.2 rfl).2 j.1 j.2]
      exact (Module31.offset_data w p a hz ho.pow (Finset.mem_range.mpr j.1.isLt) hpv true).2.2

/-- The positive-cusp exceptional pair and every cyclotomic pair are deep. -/
theorem branchMate_depth (i : I) (h : branchMate s i ≠ i) :
    B < v (r (branchMate s i)-r i) := by
  have hsimple : B < v (F.roots none-Module31.endpoint K s) := by
    exact F.deep none
  cases i with
  | none =>
    cases s with
    | false => exact (h rfl).elim
    | true => exact hsimple
  | some l =>
    cases l with
    | none =>
      cases s with
      | false => exact (h rfl).elim
      | true =>
        change B < v (2-F.roots none)
        rw [Module31.norm_sub_swap w p]
        exact hsimple
    | some j =>
      rcases j with ⟨i,b⟩
      cases b with
      | false => exact Module35.pair_depth_strict w p a s z d F i
      | true =>
        change B < v (F.roots (some (i,false))-F.roots (some (i,true)))
        rw [Module31.norm_sub_swap w p]
        exact Module35.pair_depth_strict w p a s z d F i

/-- All different blocks have depth at most the separation bound. -/
include hz ho hpv in
theorem branchCross_depth (i j : I) (hne : j ≠ i) (hm : j ≠ branchMate s i) :
    v (r j-r i) ≤ B := by
  cases i with
  | none =>
    cases j with
    | none => exact (hne rfl).elim
    | some l =>
      change v (F.roots l-2) ≤ B
      apply fixed_cross_depth w p a s z d F hz ho hpv l
      rintro ⟨hs,hl⟩
      subst s
      subst l
      exact hm rfl
  | some l =>
    cases j with
    | none =>
      change v (2-F.roots l) ≤ B
      rw [Module31.norm_sub_swap w p]
      apply fixed_cross_depth w p a s z d F hz ho hpv l
      rintro ⟨hs,hl⟩
      subst s
      subst l
      exact hm rfl
    | some j =>
      change v (F.roots j-F.roots l) ≤ B
      apply (F.cross_depth j l ?_).2
      intro he
      rcases same_block_eq_or_partner s l j he.symm with h | h
      · exact hne (congrArg some h.symm)
      · exact hm h

end Roots

section Radius
variable {K : Type*} [Field K] (w : Valuation K ℤᵐ⁰) (p : ℕ)

/-- Round up the real-valued depth threshold in the integer value group.
This preserves the strict/non-strict partition for every nonzero difference. -/
def thresholdRadius (b : ℚ) : ℤᵐ⁰ :=
  WithZero.exp ⌈b*((WithZero.log (w (p : K)) : ℤ) : ℚ)⌉

theorem lt_threshold_iff (b : ℚ) (hp0 : (p : K) ≠ 0)
    (hpv : WithZero.log (w (p : K)) ≠ 0) {x : K} (hx : x ≠ 0) :
    w x < thresholdRadius w p b ↔ b < Module25.vnorm w p x := by
  have hneg : WithZero.log (w (p : K)) < 0 := by
    have h := (WithZero.log_lt_log (w.ne_zero_iff.mpr hp0)
      (one_ne_zero : (1 : ℤᵐ⁰) ≠ 0)).2 (Module27.prime_value_lt_one w p hpv)
    simpa only [WithZero.log_one] using h
  have hnegq : ((WithZero.log (w (p : K)) : ℤ) : ℚ) < 0 := by exact_mod_cast hneg
  unfold thresholdRadius
  rw [← WithZero.log_lt_log (w.ne_zero_iff.mpr hx) WithZero.exp_ne_zero,
    WithZero.log_exp,Int.lt_ceil]
  unfold Module25.vnorm Module23.normalizedOrder
  rw [lt_div_iff_of_neg hnegq]

end Radius

section Partner
variable {K : Type*} [Field K] [CharZero K]
variable (w : Valuation K ℤᵐ⁰) (p a : ℕ) (s : Bool) (z d : K)
variable (F : Module31.CuspRootFamily w p a s z d)
local instance : DecidableEq K := Classical.decEq K
local notation "B" => (2/((p : ℚ)-1))
local notation "R" => Module35.branchRoots w p a s z d F
local notation "r" => branchRoot w p a s z d F
local notation "I" => BranchLabel (p^a/2)

def branchPartner (x : K) : K := by
  classical
  exact if h : ∃ i : I, r i = x then r (branchMate s (Classical.choose h)) else x

local notation "mate" => branchPartner w p a s z d F

theorem branchPartner_on_root (hinj : Function.Injective r) (i : I) :
    mate (r i) = r (branchMate s i) := by
  classical
  unfold branchPartner
  split
  next h =>
    have he : Classical.choose h = i := hinj (Classical.choose_spec h)
    rw [he]
  next h => exact (h ⟨i,rfl⟩).elim

variable [Fact (Nat.Prime p)] (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
variable (hpv : WithZero.log (w (p : K)) ≠ 0)

/-- The explicit partner function gives the actual separated partition. -/
include hz ho hpv in
theorem full_branch_pairing :
    Module34.Pairing w R mate (thresholdRadius w p B) ∧
      ((R).filter (fun x => mate x = x)).card ≤ 2 := by
  classical
  have h2 := (Module35.fixed_root_data w p a s z d F hz ho hpv).1
  have hinj := branchRoot_injective w p a s z d F h2
  have hm := branchPartner_on_root w p a s z d F hinj
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := branchRoot_surjective_on w p a s z d F x hx
      constructor
      · rw [hm]
        exact branchRoot_mem w p a s z d F _
      · rw [hm,hm,branchMate_involutive]
    · intro x hx hne
      obtain ⟨i,rfl⟩ := branchRoot_surjective_on w p a s z d F x hx
      rw [hm] at hne ⊢
      apply (lt_threshold_iff w p B hp0 hpv (sub_ne_zero.mpr hne)).2
      exact branchMate_depth w p a s z d F i (fun he => hne (congrArg r he))
    · intro x hx y hy hyx hym
      obtain ⟨i,rfl⟩ := branchRoot_surjective_on w p a s z d F x hx
      obtain ⟨j,rfl⟩ := branchRoot_surjective_on w p a s z d F y hy
      rw [hm] at hym
      apply le_of_not_gt
      intro ht
      have hd := (lt_threshold_iff w p B hp0 hpv (sub_ne_zero.mpr hyx)).1 ht
      exact (not_lt_of_ge (branchCross_depth w p a s z d F hz ho hpv i j
        (fun he => hyx (congrArg r he)) (fun he => hym (congrArg r he)))) hd
  · have hsub : (R).filter (fun x => mate x = x) ⊆ ({2,F.roots none} : Finset K) := by
      intro x hx
      obtain ⟨hR,hfix⟩ := Finset.mem_filter.mp hx
      obtain ⟨i,rfl⟩ := branchRoot_surjective_on w p a s z d F x hR
      rw [hm] at hfix
      have hi := hinj hfix
      rcases i with _ | (_ | ⟨i,b⟩)
      · simp [branchRoot]
      · simp [branchRoot]
      · cases b <;> simp [branchMate] at hi
    have hcard : ({2,F.roots none} : Finset K).card ≤ 2 := by
      by_cases he : (2 : K) = F.roots none <;> simp [he]
    exact (Finset.card_le_card hsub).trans hcard

/-- This proves the odd-child assertion for the actual finite branch root set.
Identifying clusters under base change to the algebraic closure and applying
the geometric DDMM criterion remain separate obligations. -/
include hz ho hpv in
theorem full_branch_odd_children {P : Finset K} (hP : Module34.IsCluster w R P)
    (children : Finset (Finset K)) (hc : ∀ C ∈ children, Module34.IsChild w R P C) :
    (children.filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  have h := full_branch_pairing w p a s z d F hz ho hpv
  exact Module34.odd_children_bound w R mate (thresholdRadius w p B) h.1 h.2 hP children hc

end Partner
end
end PaperIIClean.Module36
