import Mathlib
import NormalizedEulerKummerField

namespace PaperIIExternal.NormalizedEuler
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (N : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi N))]
local notation "E" => EulerField K xi N
local notation "U" => uCoordinate K xi N
local notation "P" => kummerPolynomial K xi N
set_option maxHeartbeats 5000000

/-- A nonzero absolute order bounded by the degree is forced to be N
when it is the order of an Nth power. -/
theorem full_index_of_power (v : Valuation E (WithZero (Multiplicative ℤ)))
    (t u : E) (hv : v t = (v u)^N)
    (pos : 0 < (WithZero.log (v t)).natAbs)
    (bound : (WithZero.log (v t)).natAbs ≤ N) :
    (WithZero.log (v t)).natAbs = N := by
  refine le_antisymm bound (Nat.le_of_dvd pos ?_)
  rw [hv, WithZero.log_pow, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact dvd_mul_right _ _

/-- For a normalized extension valuation, powers of a uniformizer up to
the base value-group index have distinct values modulo the base group.
This proves the degree bound directly, without assuming a curve theorem. -/
theorem index_le_degree (hN : N ≠ 0) (v : Valuation E (WithZero (Multiplicative ℤ)))
    (π : E) (hπ : v π = WithZero.exp (-1 : ℤ)) (e : ℕ)
    (base : ∀ r : RatFunc K, (e : ℤ) ∣ WithZero.log (v (algebraMap (RatFunc K) E r))) :
    e ≤ N := by
  classical
  have hm : Polynomial.Monic P := Polynomial.monic_X_pow_sub_C _ hN
  letI : Module.Finite (RatFunc K) E := hm.finite_adjoinRoot
  have hd : Module.finrank (RatFunc K) E = N := by
    rw [(AdjoinRoot.powerBasis' hm).finrank]
    change (kummerPolynomial K xi N).natDegree = N
    unfold kummerPolynomial
    rw [Polynomial.natDegree_X_pow_sub_C]
  have li : LinearIndependent (RatFunc K) (fun i : Fin e => π^i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha k
    by_contra hk
    let f (i : Fin e) := algebraMap (RatFunc K) E (a i) * π^i.val
    have zero : ∑ i, f i = 0 := by simpa only [f, Algebra.smul_def] using ha
    have nz : v (f k) ≠ 0 := by
      unfold f
      rw [map_mul, map_pow, hπ]
      exact mul_ne_zero (v.ne_zero_iff.mpr ((map_ne_zero (algebraMap (RatFunc K) E)).mpr hk))
        (pow_ne_zero _ WithZero.exp_ne_zero)
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (f i))
      ⟨k,Finset.mem_univ _⟩
    have nj : v (f j) ≠ 0 := (lt_of_lt_of_le (pos_of_ne_zero nz) (hmax k (Finset.mem_univ _))).ne'
    apply nj
    refine (v.map_sum_eq_of_lt (f := f) hj ?_).symm.trans (by rw [zero,map_zero])
    intro i hi
    have neq : i ≠ j := by simpa using hi
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) ?_
    intro eq
    have order (r : Fin e) (nr : v (f r) ≠ 0) :
        WithZero.log (v (f r)) =
          WithZero.log (v (algebraMap (RatFunc K) E (a r))) - r.val := by
      unfold f at nr ⊢
      rw [map_mul, map_pow, hπ] at nr ⊢
      rw [WithZero.log_mul (mul_ne_zero_iff.mp nr).1 (mul_ne_zero_iff.mp nr).2,
        WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, mul_neg_one, sub_eq_add_neg]
    have he := congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) eq
    rw [order i (ne_of_eq_of_ne eq nj),order j nj] at he
    have div : (e : ℤ) ∣ (i.val : ℤ) - j.val := by
      rw [show (i.val : ℤ) - j.val = WithZero.log (v (algebraMap (RatFunc K) E (a i))) -
        WithZero.log (v (algebraMap (RatFunc K) E (a j))) by omega]
      exact dvd_sub (base _) (base _)
    obtain ⟨b,hb⟩ := div
    have dd : e ∣ ((i.val : ℤ) - j.val).natAbs := by
      rw [hb,Int.natAbs_mul,Int.natAbs_natCast]
      exact dvd_mul_right _ _
    have hdiff : i.val ≠ j.val := fun h => neq (Fin.ext h)
    have := Nat.le_of_dvd (by omega : 0 < ((i.val : ℤ) - j.val).natAbs) dd
    omega
  simpa only [Fintype.card_fin,hd] using li.fintype_card_le_finrank

/-- At any of the four branch places, restriction to the rational
function field has positive index e and the radicand has absolute
order e. Both signs give the same full ramification index. -/
theorem index_at_simple_branch (hN : N ≠ 0) (v : Valuation E (WithZero (Multiplicative ℤ)))
    (π : E) (hπ : v π = WithZero.exp (-1 : ℤ)) (e : ℕ) (he : 0 < e)
    (base : ∀ r : RatFunc K, (e : ℤ) ∣ WithZero.log (v (algebraMap (RatFunc K) E r)))
    (simple : (WithZero.log (v (algebraMap (RatFunc K) E (radicand K xi)))).natAbs = e) :
    e = N := by
  have h := index_le_degree K xi N hN v π hπ e base
  refine simple.symm.trans (full_index_of_power K xi N v _ U ?_ (by rwa [simple]) (by rwa [simple]))
  rw [← uCoordinate_pow, map_pow]

end
end PaperIIExternal.NormalizedEuler

namespace PaperIIExternal.EulerCharacter
open Finset
noncomputable section
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {N : ℕ}
set_option maxHeartbeats 4000000

/-- Given the geometric dimension and Lefschetz traces, compute the
actual eigenspace dimension using the normalized character sum. -/
theorem nontrivial_rank_two (hn : 0 < N) (s : Module.End K V)
    (hs : s^N = 1) (hd : (Module.finrank K V : K) = 2*(N : K)-2)
    (ht : ∀ i, 0 < i → i < N → LinearMap.trace K V (s^i) = -2)
    (a : K) (ha : a^N = 1) (hnon : a ≠ 1) :
    Module.finrank K (LinearMap.ker (s - a • (1 : Module.End K V))) = 2 := by
  have n0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have a0 : a ≠ 0 := by
    intro h
    rw [h,zero_pow hn.ne'] at ha
    exact zero_ne_one ha
  let d := a⁻¹ • s
  let S := ∑ i ∈ range N, d^i
  have per : d^N = 1 := by
    unfold d
    rw [smul_pow, inv_pow, ha, inv_one, one_smul, hs]
  have fixed : (d - 1) * S = 0 := by
    unfold S
    rw [mul_geom_sum, per, sub_self]
  have proj : LinearMap.IsProj (LinearMap.ker (s - a • (1 : Module.End K V)))
      ((N : K)⁻¹ • S) := by
    constructor
    · intro x
      have h := LinearMap.congr_fun fixed x
      change a⁻¹ • s (S x) - S x = 0 at h
      have he := congrArg (fun y : V => a • y) (sub_eq_zero.mp h)
      simp only [smul_smul, mul_inv_cancel₀ a0, one_smul] at he
      rw [LinearMap.mem_ker,LinearMap.smul_apply,map_smul]
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,he,sub_self,smul_zero]
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      change s x - a • x = 0 at hx
      have dx : d x = x := by
        change a⁻¹ • s x = x
        rw [sub_eq_zero.mp hx, smul_smul, inv_mul_cancel₀ a0, one_smul]
      have pw (i : ℕ) : (d^i) x = x := by
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, dx]
      unfold S
      rw [LinearMap.smul_apply,LinearMap.sum_apply]
      simp only [pw, sum_const, card_range]
      rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ n0, one_smul]
  have sum0 : (∑ i ∈ range N, (a⁻¹)^i) = 0 := by
    have g := geom_sum_mul a⁻¹ N
    rw [inv_pow,ha,inv_one,sub_self] at g
    exact (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr (by simpa using hnon))
  have ev (i : ℕ) (hi : i ∈ range N) :
      LinearMap.trace K V (d^i) = (if i = 0 then 2*(N : K) else 0) - (a⁻¹)^i * 2 := by
    by_cases h : i = 0
    · rw [h,pow_zero,LinearMap.trace_one,hd,if_pos rfl,pow_zero,one_mul]
    · unfold d
      rw [smul_pow,map_smul,ht i (Nat.pos_of_ne_zero h) (mem_range.mp hi),if_neg h,smul_eq_mul]
      ring
  have tr : LinearMap.trace K V ((N : K)⁻¹ • S) = 2 := by
    unfold S
    rw [map_smul, map_sum, sum_congr rfl ev, sum_sub_distrib, ← sum_mul, sum0, zero_mul,
      sub_zero, sum_ite_eq', if_pos (mem_range.mpr hn), smul_eq_mul, mul_comm 2,
      ← mul_assoc, inv_mul_cancel₀ n0, one_mul]
  rw [proj.trace] at tr
  exact_mod_cast tr
theorem rank_two_for_each_label (s : Module.End K V)
    (hs : s^N = 1) (hd : (Module.finrank K V : K) = 2*(N : K)-2)
    (ht : ∀ i, 0 < i → i < N → LinearMap.trace K V (s^i) = -2)
    (z : K) (hz : IsPrimitiveRoot z N) (k : ℕ) (hk : 0 < k) (hlt : k < N) :
    Module.finrank K (LinearMap.ker (s - (z^k) • (1 : Module.End K V))) = 2 ∧
      (IsPrimitiveRoot (z^k) N ↔ k.Coprime N) := by
  have hn := hk.trans hlt
  refine ⟨nontrivial_rank_two hn s hs hd ht (z^k) ?_ ?_,?_⟩
  · rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  · exact fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hk ((hz.pow_eq_one_iff_dvd k).mp h))
  · simpa only [Nat.coprime_comm] using hz.pow_iff_coprime hn k

/-- Fourier resolution of the identity gives spanning, including
the trivial label, without an eigenbasis hypothesis. -/
theorem euler_eigenvectors_span (hn : 0 < N) (z : K) (hz : IsPrimitiveRoot z N)
    (s : Module.End K V) (hs : s^N = 1) :
    Submodule.span K {v : V | ∃ k : ℕ, k < N ∧ s v = z^k • v} = ⊤ := by
  let W := Submodule.span K {v : V | ∃ k : ℕ, k < N ∧ s v = z^k • v}
  let d := fun k : ℕ => (z^k)⁻¹ • s
  let A := fun k : ℕ => ∑ i ∈ range N, (d k)^i
  have nz : z ≠ 0 := by
    intro e
    have h := hz.pow_eq_one
    rw [e,zero_pow hn.ne'] at h
    exact zero_ne_one h
  have mem (x : V) (k : ℕ) (hk : k ∈ range N) : A k x ∈ W := by
    have per : (d k)^N = 1 := by
      unfold d
      rw [smul_pow,inv_pow,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,
        one_pow,inv_one,one_smul,hs]
    have fixA : (d k - 1) * A k = 0 := by
      unfold A
      rw [mul_geom_sum,per,sub_self]
    have e := LinearMap.congr_fun fixA x
    change (z^k)⁻¹ • s (A k x) - A k x = 0 at e
    have he := congrArg (fun y : V => z^k • y) (sub_eq_zero.mp e)
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero k nz),one_smul] at he
    exact Submodule.subset_span ⟨k,mem_range.mp hk,he⟩
  have ortho (i : ℕ) (hi : i ∈ range N) :
      (∑ k ∈ range N, (d k)^i) = if i = 0 then (N : K) • (1 : Module.End K V) else 0 := by
    by_cases h : i = 0
    · rw [if_pos h,h]
      simp only [pow_zero,sum_const,card_range,Nat.cast_smul_eq_nsmul]
    rw [if_neg h]
    have hn1 : z^i ≠ 1 := fun e => (not_le_of_gt (mem_range.mp hi))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero h) ((hz.pow_eq_one_iff_dvd i).mp e))
    have g := geom_sum_mul (z^i)⁻¹ N
    rw [inv_pow,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow,inv_one,sub_self] at g
    have zero := (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr (by simpa using hn1))
    have term (k : ℕ) (_ : k ∈ range N) :
        (d k)^i = ((z^i)⁻¹)^k • s^i := by
      unfold d
      rw [smul_pow,inv_pow,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm]
    rw [sum_congr rfl term,← sum_smul,zero,zero_smul]
  have total : (∑ k ∈ range N, A k) = (N : K) • (1 : Module.End K V) := by
    unfold A
    rw [sum_comm,sum_congr rfl ortho,sum_ite_eq',if_pos (mem_range.mpr hn)]
  apply top_unique
  intro x _
  have h : (∑ k ∈ range N, A k) x ∈ W := by
    rw [LinearMap.sum_apply]
    exact W.sum_mem (mem x)
  rw [total,LinearMap.smul_apply,Module.End.one_apply] at h
  have n0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [smul_smul,inv_mul_cancel₀ n0,one_smul] using W.smul_mem (N : K)⁻¹ h

end
end PaperIIExternal.EulerCharacter
#print axioms PaperIIExternal.NormalizedEuler.full_index_of_power
#print axioms PaperIIExternal.NormalizedEuler.index_le_degree
#print axioms PaperIIExternal.NormalizedEuler.index_at_simple_branch
#print axioms PaperIIExternal.EulerCharacter.nontrivial_rank_two
#print axioms PaperIIExternal.EulerCharacter.rank_two_for_each_label
#print axioms PaperIIExternal.EulerCharacter.euler_eigenvectors_span
