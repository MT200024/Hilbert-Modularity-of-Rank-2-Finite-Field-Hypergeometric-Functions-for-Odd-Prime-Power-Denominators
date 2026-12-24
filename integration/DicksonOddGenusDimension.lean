import ActualDicksonLaurentComparison
import PaperIIClean.DicksonCuspFactorization
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
namespace PaperIIExternal
noncomputable section
universe u
/-- Every critical value of the actual Dickson polynomial in characteristic zero
is an endpoint. Reuse the proved cleared first-derivative identity rather than
introducing an assumed discriminant or a separability premise. -/
theorem dickson_shift_separable_closed (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] (n : ℕ) (hn : 0 < n) (s : K)
    (hp : s ≠ 2) (hm : s ≠ -2) :
    (PaperIIClean.Module26.D K n - C s).Separable := by
  rw [separable_def]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K _ _).2
  intro x
  change (PaperIIClean.Module26.D K n - C s).eval x ≠ 0 ∨
    (derivative (PaperIIClean.Module26.D K n - C s)).eval x ≠ 0
  by_cases hr : (PaperIIClean.Module26.D K n - C s).eval x = 0
  · right
    intro hd
    have hxval : (PaperIIClean.Module26.D K n).eval x = s :=
      sub_eq_zero.mp (by simpa only [eval_sub, eval_C] using hr)
    have hxder : (derivative (PaperIIClean.Module26.D K n)).eval x = 0 := by
      simpa only [derivative_sub, derivative_C, sub_zero] using hd
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (x^2 - 4) (n := 2) (by decide)
    let u : K := (x+w)/2
    let v : K := (x-w)/2
    have huv : u*v = 1 := by
      dsimp [u,v]
      linear_combination -(1/4 : K)*hw
    have hu : u ≠ 0 := by
      intro he
      simp [he] at huv
    have hv : v = u⁻¹ := by
      calc
        v = u⁻¹ * (u*v) := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
        _ = u⁻¹ := by rw [huv, mul_one]
    have hx : x = u+u⁻¹ := by
      rw [← hv]
      dsimp [u,v]
      ring
    have hval := PaperIIClean.Module26.D_eval u hu n
    have hder := PaperIIClean.Module26.first_identity u hu n
    rw [← hx] at hval hder
    rw [hxder, mul_zero] at hder
    have hnK : (n : K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have heq : u^n = (u⁻¹)^n :=
      sub_eq_zero.mp ((mul_eq_zero.mp hder.symm).resolve_left hnK)
    have hprod : u^n * (u⁻¹)^n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
    have hsq : s^2 = (4 : K) := by
      rw [← hxval, hval]
      calc
        (u^n + (u⁻¹)^n)^2 = 4*(u^n*(u⁻¹)^n) := by rw [heq]; ring
        _ = 4 := by rw [hprod, mul_one]
    have hzero : (s-2)*(s+2) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hzero with h | h
    · exact hp (sub_eq_zero.mp h)
    · apply hm
      linear_combination h
  · exact Or.inl hr

set_option maxHeartbeats 12000000 in
/-- The actual branch polynomial is separable without an extra geometric
hypothesis; the proof descends from the algebraic closure. -/
theorem dickson_branch_separable_nonsingular (L : Type u) [Field L] [CharZero L]
    (n : ℕ) (hn : 0 < n) (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1) :
    (PaperIIClean.Module42.manuscriptBranch L n xi).Separable := by
  let s : L := 4*(xi : L)-2
  have h0L : (xi : L) ≠ 0 := by exact_mod_cast h0
  have h1L : (xi : L) ≠ 1 := by exact_mod_cast h1
  have hp : s ≠ 2 := by
    intro h
    apply h1L
    dsimp [s] at h
    linear_combination (1/4 : L)*h
  have hm : s ≠ -2 := by
    intro h
    apply h0L
    dsimp [s] at h
    linear_combination (1/4 : L)*h
  have hbranch : PaperIIClean.Module42.manuscriptBranch L n xi =
      ((Polynomial.X : L[X]) - C (2 : L)) * (PaperIIClean.Module26.D L n - C s) := by
    unfold PaperIIClean.Module42.manuscriptBranch
    have h : PaperIIClean.Module26.D L n + C 2 - C (4*(xi : L)) =
        PaperIIClean.Module26.D L n - C s := by
      dsimp [s]
      rw [map_sub]
      abel
    rw [h]
  let K := AlgebraicClosure L
  let f : L →+* K := algebraMap L K
  have hmap : (PaperIIClean.Module26.D L n).map f = PaperIIClean.Module26.D K n := by
    unfold PaperIIClean.Module26.D
    rw [Polynomial.map_map]
    congr 1 <;> exact Subsingleton.elim _ _
  have hpK : f s ≠ (2 : K) := by
    intro h
    apply hp
    apply f.injective
    simpa only [map_ofNat] using h
  have hmK : f s ≠ (-2 : K) := by
    intro h
    apply hm
    apply f.injective
    simpa only [map_neg, map_ofNat] using h
  apply (Polynomial.separable_map f).mp
  rw [hbranch]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, hmap, map_ofNat, Polynomial.map_ofNat]
  apply (separable_X_sub_C (x := (2 : K))).mul
    (dickson_shift_separable_closed K n hn (f s) hpK hmK)
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K _ _).2
  intro x
  change ((Polynomial.X : K[X]) - C (2 : K)).eval x ≠ 0 ∨
    (PaperIIClean.Module26.D K n-C (f s)).eval x ≠ 0
  by_cases hx : x = 2
  · right
    subst x
    simpa only [eval_sub, eval_C, eval_ofNat, PaperIIClean.Module27.endpoint_plus_value]
      using sub_ne_zero.mpr (Ne.symm hpK)
  · left
    simpa only [eval_sub, eval_X, eval_C, eval_ofNat] using sub_ne_zero.mpr hx

variable (L : Type u) [Field L] [CharZero L] (N : ℕ) (xi : ℚ) (ho : Odd N)
include ho

theorem dickson_odd_branch_degree :
    (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree =
      2 * ((N - 1) / 2) + 2 := by
  obtain ⟨k,hk⟩ := ho
  have hn : 0 < N := by omega
  obtain ⟨hm,hd⟩ := PaperIIClean.Module28.shifted_D L hn (4 * (xi : L) - 2)
  unfold PaperIIClean.Module42.manuscriptBranch
  have eq : PaperIIClean.Module26.D L N + C 2 - C (4 * (xi : L)) =
      PaperIIClean.Module26.D L N - C (4 * (xi : L) - 2) := by
    rw [map_sub]
    abel
  rw [eq,natDegree_mul (monic_X_sub_C (2 : L)).ne_zero hm.ne_zero,natDegree_X_sub_C,hd]
  omega

local notation "d" => dickson_odd_branch_degree L N xi ho
local notation "m" => ((N - 1) / 2)

set_option maxHeartbeats 12000000 in
theorem dickson_odd_genus_and_dimension
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    letI := dickson_smooth_projective_curve L N m xi d hs
    genus (gluedCurveStructure L N m xi d) = (N - 1) / 2 ∧
      topologicalKrullDim (dicksonJacobian L N m xi d).J.left =
        (((N - 1) / 2 : ℕ) : WithBot ℕ∞) := by
  letI := dickson_smooth_projective_curve L N m xi d hs
  exact ⟨dickson_genus_exact L N m xi d, dickson_jacobian_dimension_exact L N m xi d hs⟩

set_option maxHeartbeats 12000000 in
/-- The genus and Jacobian dimension of Proposition 15, with separability
proved from the manuscript's nonsingular specialization hypotheses. -/
theorem dickson_odd_genus_and_dimension_nonsingular (h0 : xi ≠ 0) (h1 : xi ≠ 1) :
    let hs := dickson_branch_separable_nonsingular L N
      (show 0 < N by obtain ⟨k,hk⟩ := ho; omega) xi h0 h1
    letI := dickson_smooth_projective_curve L N m xi d hs
    genus (gluedCurveStructure L N m xi d) = (N - 1) / 2 ∧
      topologicalKrullDim (dicksonJacobian L N m xi d).J.left =
        (((N - 1) / 2 : ℕ) : WithBot ℕ∞) := by
  exact dickson_odd_genus_and_dimension L N xi ho
    (dickson_branch_separable_nonsingular L N
      (show 0 < N by obtain ⟨k,hk⟩ := ho; omega) xi h0 h1)

end
end PaperIIExternal

#print axioms PaperIIExternal.dickson_odd_branch_degree
#print axioms PaperIIExternal.dickson_odd_genus_and_dimension

#print axioms PaperIIExternal.dickson_shift_separable_closed
#print axioms PaperIIExternal.dickson_branch_separable_nonsingular
#print axioms PaperIIExternal.dickson_odd_genus_and_dimension_nonsingular
