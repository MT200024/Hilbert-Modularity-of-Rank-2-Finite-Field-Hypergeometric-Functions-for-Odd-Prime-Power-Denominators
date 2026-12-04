import PaperIIClean.DicksonRootFamilies
import PaperIIClean.ClosedDiscParity
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Splits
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
    refine ⟨?_,(fun h => by cases h),fun _ => ⟨hd,fun i b => (ht i b).2⟩⟩
    intro l
    cases l with
    | none => exact h0
    | some l => exact (ht l.1 l.2).1

/-- The full polynomial is monic of the asserted degree. -/
theorem full_branch_degree (hN : 0 < p^a) :
    (fullBranchPolynomial (K := K) p a s d).Monic ∧
      (fullBranchPolynomial (K := K) p a s d).natDegree = p^a+1 := by
  obtain ⟨hm,hd⟩ := Module31.cusp_degree (K := K) (p^a) hN s d
  unfold fullBranchPolynomial
  refine ⟨(monic_X_sub_C (2 : K)).mul hm,?_⟩
  rw [natDegree_mul (monic_X_sub_C (2 : K)).ne_zero hm.ne_zero,
    natDegree_X_sub_C,hd]
  omega

local instance : DecidableEq K := Classical.decEq K

/-- Equality of the distinct root set with the deduplicated polynomial roots. -/
theorem full_branch_roots_toFinset (hN : 0 < p^a) :
    (fullBranchPolynomial p a s d).roots.toFinset = branchRoots w p a s z d F := by
  classical
  have hn := (full_branch_degree p a s d hN).1.ne_zero
  ext x
  rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def,full_branch_exhaustion w p a s z d F]

/-- Having as many distinct roots as the degree proves splitting and that
there are no repeated roots. -/
theorem full_branch_splits_and_nodup (ho : Odd (p^a)) (h2 : ∀ l, F.roots l ≠ 2) :
    (fullBranchPolynomial p a s d).Splits ∧
      (fullBranchPolynomial p a s d).roots.Nodup := by
  classical
  have hN : 0 < p^a := by obtain ⟨k,hk⟩ := ho; omega
  let P := fullBranchPolynomial (K := K) p a s d
  have hd : P.natDegree = p^a+1 := (full_branch_degree p a s d hN).2
  have hc : P.roots.toFinset.card = p^a+1 := by
    rw [show P.roots.toFinset = branchRoots w p a s z d F from
      full_branch_roots_toFinset w p a s z d F hN,
      full_branch_card w p a s z d F ho h2]
  have hl : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hu := P.card_roots'
  have he : P.roots.card = P.natDegree := by omega
  refine ⟨splits_iff_card_roots.mpr he,?_⟩
  change P.roots.Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  calc
    P.roots.toFinset.card = p^a+1 := hc
    _ = P.roots.card := hd.symm.trans he.symm

/-- All roots in every extension field come from the already constructed
finite set. This includes the algebraic closure used for clusters. -/
theorem full_branch_extension_exhaustion {E : Type*} [Field E] (f : K →+* E)
    (ho : Odd (p^a)) (h2 : ∀ l, F.roots l ≠ 2) (x : E) :
    ((fullBranchPolynomial p a s d).map f).eval x = 0 ↔
      ∃ y ∈ branchRoots w p a s z d F, f y = x := by
  classical
  have hN : 0 < p^a := by obtain ⟨k,hk⟩ := ho; omega
  let P := fullBranchPolynomial (K := K) p a s d
  have hP : P ≠ 0 := (full_branch_degree p a s d hN).1.ne_zero
  have hs : P.Splits := (full_branch_splits_and_nodup w p a s z d F ho h2).1
  have hset := full_branch_roots_toFinset w p a s z d F hN
  change (P.map f).eval x = 0 ↔ _
  rw [← IsRoot.def,← mem_roots (Polynomial.map_ne_zero hP),
    hs.roots_map_of_injective f.injective,Multiset.mem_map]
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨y,by rw [← hset]; exact Multiset.mem_toFinset.mpr hy,he⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨y,Multiset.mem_toFinset.mp (hset.symm ▸ hy),he⟩

/-- The signed expression is exactly the same manuscript polynomial at
both cusps, with x=xi or 1-xi respectively. -/
theorem signed_branch_identity (xi : K) :
    fullBranchPolynomial p a s (if s then -(4*(1-xi)) else 4*xi) =
      (X-C 2)*(Module26.D K (p^a)+C 2-C (4*xi)) := by
  cases s
  · simp [fullBranchPolynomial,Module31.cuspPolynomial,Module31.cuspBase,Module31.endpoint]
  · change (X-C 2)*(Module26.D K (p^a)-C 2-C (-(4*(1-xi)))) = _
    have hc : C (2 : K) + C 2 = C (4 : K) := by rw [← map_add]; norm_num
    have hd : C (-(4*(1-xi))) = C (4*xi) - C (4 : K) := by
      rw [← map_sub]
      congr 1
      ring
    rw [hd,← hc]
    ring


end
end PaperIIClean.Module35
