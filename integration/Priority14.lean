import Priority14Index
import NormalizedEulerInvolution
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/- The full group of automorphisms over the x-line, on the actual field. -/
namespace PaperIIExternal.NormalizedEuler
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (N : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi N))]
local notation "E" => EulerField K xi N
local notation "U" => uCoordinate K xi N
local notation "x₀" => xCoordinate K xi N
local notation "P" => kummerPolynomial K xi N
set_option maxHeartbeats 5000000

/-- At the four branch loci the value of the radicand is the value of
the local parameter or its inverse. At other finite points it is a unit.
The first line covers both zero and infinity. -/
theorem branch_values (h0 : xi ≠ 0) (h1 : xi ≠ 1)
    (v : Valuation E (WithZero (Multiplicative ℤ)))
    (triv : ∀ a : K, a ≠ 0 → v (algebraMap K E a) = 1) :
    (v x₀ ≠ 1 → (v U)^N = v x₀) ∧
    (v (1 - x₀) < 1 → (v U)^N = (v (1 - x₀))⁻¹) ∧
    (v (1 - algebraMap K E xi * x₀) < 1 → (v U)^N = v (1 - algebraMap K E xi * x₀)) ∧
    (v x₀ = 1 → v (1 - x₀) = 1 → v (1 - algebraMap K E xi * x₀) = 1 → (v U)^N = 1) := by
  let a := algebraMap K E xi
  have ha : v a = 1 := triv xi h0
  have hb : v (a - 1) = 1 := by
    simpa only [map_sub, map_one, a] using triv (xi - 1) (sub_ne_zero.mpr h1)
  have hc : v (1 - a) = 1 := by rw [← neg_sub a 1, v.map_neg, hb]
  have h := uCoordinate_pow K xi N
  unfold radicand at h
  rw [map_div₀,map_mul,map_sub,map_one,map_mul,map_sub,map_one] at h
  change U^N = x₀ * (1 - a*x₀) / (1 - x₀) at h
  have val : (v U)^N = v x₀ * v (1 - a*x₀) / v (1 - x₀) := by
    rw [← v.map_pow,h,v.map_div,v.map_mul]
  have near {b : E} (lt : v (1 - b) < 1) : v b = 1 := by
    have l : v (1 - b) < v 1 := by rwa [map_one]
    simpa only [sub_sub_cancel, map_one] using v.map_sub_eq_of_lt_left l
  refine ⟨?_,?_,?_,?_⟩
  · intro ne
    rcases ne.lt_or_gt with lt | gt
    · have s : v x₀ < v 1 := by rwa [map_one]
      have t : v (a*x₀) < v 1 := by rwa [map_mul, ha, one_mul, map_one]
      rw [val, v.map_sub_eq_of_lt_left s, v.map_sub_eq_of_lt_left t, map_one, mul_one, div_one]
    · have s : v 1 < v x₀ := by rwa [map_one]
      have t : v 1 < v (a*x₀) := by rwa [map_mul, ha, one_mul, map_one]
      rw [val, v.map_sub_eq_of_lt_right s, v.map_sub_eq_of_lt_right t, map_mul, ha, one_mul,
        mul_div_cancel_right₀ _ (zero_lt_one.trans gt).ne']
  · intro lt
    have t : v (a * (1 - x₀)) < v (1 - a) := by rwa [map_mul, ha, one_mul, hc]
    have b : v (1 - a*x₀) = 1 := by
      rw [show 1 - a*x₀ = (1 - a) + a*(1 - x₀) by ring, v.map_add_eq_of_lt_left t, hc]
    rw [val,near lt,b,one_mul,one_div]
  · intro lt
    have x := near lt
    rw [map_mul,ha,one_mul] at x
    have t : v (1 - a*x₀) < v (a - 1) := by rwa [hb]
    have b : v (1 - x₀) = 1 := by
      have u := v.map_add_eq_of_lt_left t
      rw [show a - 1 + (1 - a*x₀) = a*(1 - x₀) by ring, map_mul, ha, one_mul, hb] at u
      exact u
    rw [val,x,b,one_mul,div_one]
  · intro x y z
    rw [val,x,y,z,one_mul,div_one]

theorem deck_power_root (z : K) (hz : z^N = 1) (i : ℕ) : (z^i)^N = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]

theorem deck_over_x [NeZero N] (z : K) (hz : IsPrimitiveRoot z N)
    (f : E →ₐ[K] E) (hx : f x₀ = x₀) :
    ∃! i : Fin N, f = deckHom K xi N (z^i.val) (deck_power_root K N z hz.pow_eq_one i.val) := by
  let ι := AdjoinRoot.ofAlgHom K P
  have fixed : f.comp ι = ι := ratFunc_algHom_ext K _ _ hx
  have hu := uCoordinate_ne_zero K xi N (NeZero.ne N)
  have hpow : (f U / U)^N = 1 := by
    rw [div_pow, ← map_pow, uCoordinate_pow]
    have h : f (ι (radicand K xi)) = ι (radicand K xi) :=
      DFunLike.congr_fun fixed _
    change f (ι (radicand K xi)) / ι (radicand K xi) = 1
    rw [h]
    apply div_self
    change algebraMap (RatFunc K) E (radicand K xi) ≠ 0
    rw [← uCoordinate_pow]
    exact pow_ne_zero _ hu
  have hζ := hz.map_of_injective (algebraMap K E).injective
  obtain ⟨i,hi,he⟩ := hζ.eq_pow_of_pow_eq_one hpow
  have eq : f = deckHom K xi N (z^i) (deck_power_root K N z hz.pow_eq_one i) := by
    apply AdjoinRoot.algHom_ext'
    · apply ratFunc_algHom_ext K
      change f x₀ = deckHom K xi N (z^i) (deck_power_root K N z hz.pow_eq_one i) x₀
      rw [hx, deckHom_x]
    · change f U = deckHom K xi N (z^i) (deck_power_root K N z hz.pow_eq_one i) U
      rw [deckHom_u, map_pow]
      exact (div_eq_iff hu).mp he.symm
  refine ⟨⟨i,hi⟩,eq,?_⟩
  intro j hj
  have e := DFunLike.congr_fun (hj.symm.trans eq) U
  rw [deckHom_u,deckHom_u] at e
  exact Fin.ext (hz.pow_inj j.isLt hi ((algebraMap K E).injective (mul_right_cancel₀ hu e)))

theorem deck_over_x_classification [NeZero N] (z : K) (hz : IsPrimitiveRoot z N) :
    Nonempty (Fin N ≃ {f : E ≃ₐ[K] E // f x₀ = x₀}) := by
  have nz : z ≠ 0 := by
    intro he
    have h := hz.pow_eq_one
    rw [he,zero_pow (NeZero.ne N)] at h
    exact zero_ne_one h
  let σ (i : Fin N) : {f : E ≃ₐ[K] E // f x₀ = x₀} :=
    ⟨eulerDeck K xi N (z^i.val) (deck_power_root K N z hz.pow_eq_one i.val)
      (pow_ne_zero _ nz), deckHom_x K xi N (z^i.val) (deck_power_root K N z hz.pow_eq_one i.val)⟩
  refine ⟨Equiv.ofBijective σ ⟨?_,?_⟩⟩
  · intro i j e
    have h := congrArg (fun a : {f : E ≃ₐ[K] E // f x₀ = x₀} => a.val U) e
    change deckHom K xi N (z^i.val) (deck_power_root K N z hz.pow_eq_one i.val) U =
      deckHom K xi N (z^j.val) (deck_power_root K N z hz.pow_eq_one j.val) U at h
    rw [deckHom_u,deckHom_u] at h
    exact Fin.ext (hz.pow_inj i.isLt j.isLt ((algebraMap K E).injective
      (mul_right_cancel₀ (uCoordinate_ne_zero K xi N (NeZero.ne N)) h)))
  · rintro ⟨f,hf⟩
    obtain ⟨i,hi,_⟩ := deck_over_x K xi N z hz f.toAlgHom hf
    refine ⟨i,Subtype.ext ?_⟩
    apply AlgEquiv.ext
    intro y
    exact DFunLike.congr_fun hi.symm y
/-- The two chart equations have the same palindromic form. -/
theorem chart_equation (hn : N ≠ 0) (b : Bool) :
    (eulerChartV K xi N b)^2 = ((eulerChartU K xi N b)^N)^2 +
      2*(1-2*algebraMap K E xi)*(eulerChartU K xi N b)^N + 1 := by
  cases b
  · exact eulerHyperellipticV_sq K xi N
  · simp only [eulerChartV,eulerChartU,if_true,div_pow,eulerHyperellipticV_sq,inv_pow]
    have h : U^N ≠ 0 := pow_ne_zero _ (uCoordinate_ne_zero K xi N hn)
    have hu := uCoordinate_ne_zero K xi N hn
    field_simp [h,hu] <;> ring

omit [Fact (Irreducible (kummerPolynomial K xi N))] in
/-- On either chart the fixed-point equations for a nonidentity
rotation give the two points with coordinates (0, ±1). The linear
coefficient of the parameter difference is a unit. -/
theorem rotation_fixed_points (hn : N ≠ 0) (z : K) (hz : z ≠ 1)
    (b : Bool) (u v : K) :
    let a := if b then z⁻¹ else z
    IsUnit (a - 1) ∧
    ((v^2 = (u^N)^2 + 2*(1-2*xi)*u^N + 1 ∧ a*u = u) ↔
      u = 0 ∧ (v = 1 ∨ v = -1)) := by
  intro a
  have ne : a ≠ 1 := by cases b <;> simp [a,hz]
  refine ⟨isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne),?_⟩
  constructor
  · rintro ⟨eq,fixed⟩
    have zero : u = 0 := by
      by_contra hu
      exact ne (mul_right_cancel₀ hu (fixed.trans (one_mul u).symm))
    refine ⟨zero,?_⟩
    have hv : v^2 = 1 := by simpa [zero,zero_pow hn] using eq
    have hprod : (v-1)*(v+1) = 0 := by linear_combination hv
    exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  · rintro ⟨rfl,rfl | rfl⟩ <;> simp [zero_pow hn]

/-- At a linear coordinate t with nonunit value, there is no cancellation
between distinct monomial orders. Thus the base value group is generated
by the order of t as soon as x can be recovered polynomially from t. -/
theorem rational_base_divisibility
    (v : Valuation E (WithZero (Multiplicative ℤ)))
    (triv : ∀ a : K, a ≠ 0 → v (algebraMap K E a) = 1)
    (t : E) (ht : v t ≠ 0) (hnt : v t ≠ 1)
    (gen : ∃ p : Polynomial K, x₀ = Polynomial.aeval t p)
    (r : RatFunc K) :
    ((WithZero.log (v t)).natAbs : ℤ) ∣
      WithZero.log (v (algebraMap (RatFunc K) E r)) := by
  classical
  let ι : RatFunc K →+* E := algebraMap (RatFunc K) E
  let d := WithZero.log (v t)
  have poly (p : Polynomial K) :
      ∃ q : Polynomial K, ι (algebraMap (Polynomial K) (RatFunc K) p) =
        Polynomial.aeval t q := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨p',hp'⟩ := hp
      obtain ⟨q',hq'⟩ := hq
      exact ⟨p'+q', by rw [map_add,map_add,hp',hq',map_add]⟩
    | monomial n c =>
      obtain ⟨p,hp⟩ := gen
      refine ⟨Polynomial.C c * p^n, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
        map_mul, map_pow, Polynomial.aeval_C, ← hp] <;> rfl
  have valpoly (p : Polynomial K) :
      (d.natAbs : ℤ) ∣ WithZero.log (v (ι (algebraMap (Polynomial K) (RatFunc K) p))) := by
    obtain ⟨q,hq⟩ := poly p
    rw [hq, Polynomial.aeval_eq_sum_range]
    let s := Finset.range (q.natDegree+1)
    let f (i : ℕ) := q.coeff i • t^i
    change (d.natAbs : ℤ) ∣ WithZero.log (v (∑ i ∈ s, f i))
    obtain ⟨j,hj,maxj⟩ := Finset.exists_max_image s (fun i => v (f i))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    by_cases hj0 : v (f j) = 0
    · have z : v (∑ i ∈ s, f i) = 0 :=
        le_antisymm ((v.map_sum_le (s := s) (f := f) (g := v (f j)) maxj).trans hj0.le) zero_le
      rw [z,WithZero.log_zero]
      exact dvd_zero _
    have term (i : ℕ) (hi : v (f i) ≠ 0) : v (f i) = (v t)^i := by
      have hs : q.coeff i ≠ 0 := by
        intro h
        apply hi
        simp [f,h]
      unfold f
      rw [Algebra.smul_def,map_mul,triv _ hs,one_mul,map_pow]
    have peak : v (∑ i ∈ s, f i) = v (f j) := by
      refine v.map_sum_eq_of_lt (f := f) hj ?_
      intro i hi
      rw [Finset.mem_sdiff,Finset.mem_singleton] at hi
      refine lt_of_le_of_ne (maxj i hi.1) ?_
      intro he
      apply hi.2
      apply pow_right_injective₀ (pos_of_ne_zero ht) hnt
      exact (term i (ne_of_eq_of_ne he hj0)).symm.trans (he.trans (term j hj0))
    rw [peak, term j hj0, WithZero.log_pow, nsmul_eq_mul]
    have div : (d.natAbs : ℤ) ∣ d := Int.natCast_dvd.mpr (dvd_refl d.natAbs)
    exact dvd_mul_of_dvd_right div _
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀]
  change (d.natAbs : ℤ) ∣ WithZero.log
    (v (ι (algebraMap (Polynomial K) (RatFunc K) r.num)) /
      v (ι (algebraMap (Polynomial K) (RatFunc K) r.denom)))
  by_cases a : v (ι (algebraMap (Polynomial K) (RatFunc K) r.num)) = 0
  · rw [a, zero_div, WithZero.log_zero]
    exact dvd_zero _
  by_cases b : v (ι (algebraMap (Polynomial K) (RatFunc K) r.denom)) = 0
  · rw [b, div_zero, WithZero.log_zero]
    exact dvd_zero _
  rw [WithZero.log_div a b]
  exact dvd_sub (valpoly r.num) (valpoly r.denom)

/-- For any normalized discrete extension valuation trivial on constants,
each of 0, 1, ξ⁻¹ and infinity has full ramification index N. The second
coordinate gives the signed order of U in the multiplicative convention
(log of a uniformizer is -1). No restriction index is postulated. -/
theorem euler_four_branch_orders (hN : N ≠ 0) (h0 : xi ≠ 0) (h1 : xi ≠ 1)
    (v : Valuation E (WithZero (Multiplicative ℤ)))
    (triv : ∀ a : K, a ≠ 0 → v (algebraMap K E a) = 1)
    (π : E) (hπ : v π = WithZero.exp (-1 : ℤ)) :
    (v x₀ < 1 → WithZero.log (v x₀) = -(N : ℤ) ∧ WithZero.log (v U) = -1) ∧
    (v (1 - x₀) < 1 → WithZero.log (v (1 - x₀)) = -(N : ℤ) ∧ WithZero.log (v U) = 1) ∧
    (v (1 - algebraMap K E xi * x₀) < 1 →
      WithZero.log (v (1 - algebraMap K E xi * x₀)) = -(N : ℤ) ∧ WithZero.log (v U) = -1) ∧
    (1 < v x₀ → WithZero.log (v x₀) = (N : ℤ) ∧ WithZero.log (v U) = 1) := by
  obtain ⟨hx,hy,hz,_⟩ := branch_values K xi N h0 h1 v triv
  have hu := pow_ne_zero N (v.ne_zero_iff.mpr (uCoordinate_ne_zero K xi N hN))
  have ram (t : E) (ht : v t ≠ 1)
      (gen : ∃ p : Polynomial K, x₀ = Polynomial.aeval t p)
      (pw : (v U)^N = v t ∨ (v U)^N = (v t)⁻¹) :
      (WithZero.log (v t)).natAbs = N ∧ v t ≠ 0 := by
    have tn : v t ≠ 0 := by
      intro h
      apply hu
      rcases pw with h' | h'
      · rw [h',h]
      · rw [h',h,inv_zero]
    have non : WithZero.log (v t) ≠ 0 := by
      intro h
      apply ht
      rw [← WithZero.exp_log tn,h,WithZero.exp_zero]
    refine ⟨index_at_simple_branch K xi N hN v π hπ (WithZero.log (v t)).natAbs (by omega)
      (rational_base_divisibility K xi N v triv t tn ht gen) ?_,tn⟩
    rw [← uCoordinate_pow, map_pow]
    rcases pw with h | h
    · rw [h]
    · rw [h,WithZero.log_inv,Int.natAbs_neg]
  have neg (t : E) (lt : v t < 1)
      (gen : ∃ p : Polynomial K, x₀ = Polynomial.aeval t p)
      (pw : (v U)^N = v t ∨ (v U)^N = (v t)⁻¹) :
      WithZero.log (v t) = -(N : ℤ) := by
    obtain ⟨eq,tn⟩ := ram t lt.ne gen pw
    have h := (WithZero.log_lt_log tn one_ne_zero).mpr lt
    rw [WithZero.log_one] at h
    omega
  have root (a : ℤ) (h : WithZero.log ((v U)^N) = (N : ℤ) * a) :
      WithZero.log (v U) = a := by
    rw [WithZero.log_pow,nsmul_eq_mul] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN : (N : ℤ) ≠ 0) h
  have gx : ∃ p : Polynomial K, x₀ = Polynomial.aeval x₀ p :=
    ⟨Polynomial.X, (Polynomial.aeval_X _).symm⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro lt
    have e := neg _ lt gx (.inl (hx lt.ne))
    exact ⟨e,root _ (by rw [hx lt.ne,e,mul_neg_one])⟩
  · intro lt
    have gy : ∃ p : Polynomial K, x₀ = Polynomial.aeval (1-x₀) p :=
      ⟨1-Polynomial.X, by rw [map_sub,map_one,Polynomial.aeval_X,sub_sub_cancel]⟩
    have e := neg _ lt gy (.inr (hy lt))
    exact ⟨e,root _ (by rw [hy lt,WithZero.log_inv,e,neg_neg,mul_one])⟩
  · intro lt
    have gz : ∃ p : Polynomial K, x₀ = Polynomial.aeval (1-algebraMap K E xi*x₀) p := by
      refine ⟨Polynomial.C (xi⁻¹) * (1-Polynomial.X), ?_⟩
      rw [map_mul,Polynomial.aeval_C,map_sub,map_one,Polynomial.aeval_X,sub_sub_cancel,
        map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero (algebraMap K E)).mpr h0),one_mul]
    have e := neg _ lt gz (.inl (hz lt))
    exact ⟨e,root _ (by rw [hz lt,e,mul_neg_one])⟩
  · intro gt
    obtain ⟨eq,tn⟩ := ram _ gt.ne' gx (.inl (hx gt.ne'))
    have h := (WithZero.log_lt_log one_ne_zero tn).mpr gt
    rw [WithZero.log_one] at h
    have e : WithZero.log (v x₀) = (N : ℤ) := by omega
    exact ⟨e,root _ (by rw [hx gt.ne',e,mul_one])⟩

end
end PaperIIExternal.NormalizedEuler
#print axioms PaperIIExternal.NormalizedEuler.deck_power_root
#print axioms PaperIIExternal.NormalizedEuler.deck_over_x
#print axioms PaperIIExternal.NormalizedEuler.deck_over_x_classification

#print axioms PaperIIExternal.NormalizedEuler.branch_values
#print axioms PaperIIExternal.NormalizedEuler.chart_equation
#print axioms PaperIIExternal.NormalizedEuler.rotation_fixed_points
#print axioms PaperIIExternal.NormalizedEuler.rational_base_divisibility
#print axioms PaperIIExternal.NormalizedEuler.euler_four_branch_orders

namespace PaperIIExternal.EulerCharacter
noncomputable section
open Finset
variable {K : Type*} [Field K] [CharZero K] {N : ℕ}

/-- Fixed points in the two Euler charts. The overlap requires a
nonzero parameter, so it contains no nonidentity rotation fixed point. -/
abbrev rotationFixedCharts (xi z : K) (N : ℕ) :=
  {p : Bool × K × K //
    p.2.2^2 = (p.2.1^N)^2 + 2*(1-2*xi)*p.2.1^N + 1 ∧
    (if p.1 then z⁻¹ else z)*p.2.1 = p.2.1}

theorem four_fixed_points (xi z : K) (hn : N ≠ 0) (hz : z ≠ 1) :
    Nat.card (rotationFixedCharts xi z N) = 4 := by
  let f : Bool × Bool → rotationFixedCharts xi z N := fun p =>
    ⟨(p.1, 0, if p.2 then 1 else -1), by
      apply (NormalizedEuler.rotation_fixed_points K xi N hn z hz p.1 0
        (if p.2 then 1 else -1)).2.mpr
      exact ⟨rfl, by split <;> simp⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have h' := congrArg (fun p : rotationFixedCharts xi z N => p.val) h
    cases i <;> cases j <;> norm_num [f] at h' <;> simp [h']
  have sur : Function.Surjective f := by
    rintro ⟨⟨b,u,v⟩,h⟩
    obtain ⟨rfl,rfl | rfl⟩ := (NormalizedEuler.rotation_fixed_points K xi N hn z hz b u v).2.mp h
    · exact ⟨(b,true),rfl⟩
    · exact ⟨(b,false),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩), Nat.card_eq_fintype_card]
  decide

/-- Reduce the character computation to a vanishing norm and the
fixed-point trace formula. Neither a dimension nor a trace value is
an independent input. -/
theorem euler_ranks_from_fixed_points {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (xi z : K) (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (s : Module.End K V) (hs : s^N = 1)
    (norm : ∑ i ∈ range N, s^i = 0)
    (lefschetz : ∀ i, 0 < i → i < N →
      LinearMap.trace K V (s^i) = 2 - (Nat.card (rotationFixedCharts xi (z^i) N) : K)) :
    (Module.finrank K V : K) = 2*(N : K)-2 ∧
    ∀ k : ℕ, 0 < k → k < N →
      Module.finrank K (LinearMap.ker (s - (z^k) • (1 : Module.End K V))) = 2 ∧
        (IsPrimitiveRoot (z^k) N ↔ k.Coprime N) := by
  have ht : ∀ i, 0 < i → i < N → LinearMap.trace K V (s^i) = -2 := by
    intro i hi lt
    have ne : z^i ≠ 1 := fun h =>
      (not_le_of_gt lt) (Nat.le_of_dvd hi ((hz.pow_eq_one_iff_dvd i).mp h))
    rw [lefschetz i hi lt, four_fixed_points xi _ hn.ne' ne]
    norm_num
  have tr := congrArg (LinearMap.trace K V) norm
  have ev : ∀ i ∈ range N, LinearMap.trace K V (s^i) =
      (if i = 0 then (Module.finrank K V : K) + 2 else 0) - 2 := by
    intro i hi
    by_cases h : i = 0
    · rw [h,pow_zero,LinearMap.trace_one,if_pos rfl,add_sub_cancel_right]
    · rw [ht i (Nat.pos_of_ne_zero h) (mem_range.mp hi),if_neg h,zero_sub]
  rw [map_sum, map_zero, sum_congr rfl ev, sum_sub_distrib,
    sum_ite_eq', if_pos (mem_range.mpr hn), sum_const, card_range, nsmul_eq_mul] at tr
  have hd : (Module.finrank K V : K) = 2*(N : K)-2 := by linear_combination tr
  exact ⟨hd,rank_two_for_each_label s hs hd ht z hz⟩

end
end PaperIIExternal.EulerCharacter

#print axioms PaperIIExternal.EulerCharacter.rotationFixedCharts
#print axioms PaperIIExternal.EulerCharacter.four_fixed_points
#print axioms PaperIIExternal.EulerCharacter.euler_ranks_from_fixed_points

namespace PaperIIExternal.NormalizedEuler
noncomputable section
open Polynomial Finset
universe u
variable (K : Type u) [Field K] (xi : K) (N : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi N))]
local notation "E" => EulerField K xi N
local notation "U" => uCoordinate K xi N
local notation "ι₀" => algebraMap (RatFunc K) E
set_option maxHeartbeats 6000000

/-- The actual rational function field extension is Galois, cyclic and
of degree N over any ground field containing a primitive Nth root. -/
theorem euler_cyclic_galois (z : K) (hz : IsPrimitiveRoot z N) (hn : 0 < N) :
    IsGalois (RatFunc K) E ∧ IsCyclic (E ≃ₐ[RatFunc K] E) ∧
      Module.finrank (RatFunc K) E = N := by
  letI : NeZero N := ⟨hn.ne'⟩
  have hζ : (primitiveRoots N (RatFunc K)).Nonempty :=
    ⟨_, (mem_primitiveRoots hn).mpr
      (hz.map_of_injective (algebraMap K (RatFunc K)).injective)⟩
  have h : Irreducible ((X : Polynomial (RatFunc K)) ^ N - C (radicand K xi)) :=
    (inferInstance : Fact (Irreducible (kummerPolynomial K xi N))).out
  letI : IsSplittingField (RatFunc K) E ((X : Polynomial (RatFunc K)) ^ N - C (radicand K xi)) :=
    isSplittingField_AdjoinRoot_X_pow_sub_C hζ h
  exact ⟨isGalois_of_isSplittingField_X_pow_sub_C hζ h E,
    isCyclic_of_isSplittingField_X_pow_sub_C hζ h E,
    finrank_of_isSplittingField_X_pow_sub_C hζ h E⟩

/-- On the entire Euler field, averaging over deck transformations
without dividing by N lands in K(x). -/
theorem euler_deck_sum_in_base (z : K) (hz : IsPrimitiveRoot z N) (y : E) :
    ∃ b : RatFunc K, ι₀ b =
      ∑ j ∈ range N, deckHom K xi N (z^j) (deck_power_root K N z hz.pow_eq_one j) y := by
  let σ := fun j : ℕ => deckHom K xi N (z^j) (deck_power_root K N z hz.pow_eq_one j)
  change ∃ b : RatFunc K, ι₀ b = ∑ j ∈ range N, σ j y
  refine AdjoinRoot.induction_on (kummerPolynomial K xi N) y ?_
  intro f
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b, ?_⟩
    simp only [map_add, ha, hb, sum_add_distrib]
  | monomial m c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    change ∃ b : RatFunc K, ι₀ b = ∑ j ∈ range N, σ j (ι₀ c * U^m)
    have term : (∑ j ∈ range N, σ j (ι₀ c * U^m)) =
        algebraMap K E (∑ j ∈ range N, (z^m)^j) * (ι₀ c * U^m) := by
      rw [map_sum, sum_mul]
      refine sum_congr rfl ?_
      intro j _
      have hc : σ j (ι₀ c) = ι₀ c := by
        change deckHom K xi N (z^j) (deck_power_root K N z hz.pow_eq_one j)
          (AdjoinRoot.of (kummerPolynomial K xi N) c) = _
        unfold deckHom
        set_option backward.isDefEq.respectTransparency false in
          rw [AdjoinRoot.liftAlgHom_of]
        rfl
      rw [map_mul, hc, map_pow]
      unfold σ
      rw [deckHom_u, mul_pow, ← map_pow, ← pow_mul z j m, Nat.mul_comm j m, pow_mul]
      ring
    rw [term]
    by_cases h : N ∣ m
    · obtain ⟨a,rfl⟩ := h
      refine ⟨(N : RatFunc K) * (c * radicand K xi ^ a), ?_⟩
      rw [pow_mul z N a, hz.pow_eq_one, pow_mul U N a, uCoordinate_pow]
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, map_mul,
        map_natCast, map_pow]
    · have g := geom_sum_mul (z^m) N
      rw [← pow_mul, Nat.mul_comm m N, pow_mul, hz.pow_eq_one, one_pow, sub_self] at g
      have vanish := (mul_eq_zero.mp g).resolve_right
        (sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd m).mp h))
      exact ⟨0, by rw [vanish, map_zero, map_zero, zero_mul]⟩

/-- The valuation at zero excludes every nontrivial Fourier mode from
the relative algebraic closure. This uses the actual radicand rather
than any assumption of geometric connectedness. -/
theorem euler_algebraic_mode_zero (hn : N ≠ 0)
    (k : ℕ) (hk : 0 < k) (hlt : k < N)
    (w : E) (halg : w ∈ algebraicClosure K E)
    (b : RatFunc K) (he : ι₀ b = w * U^k) : w = 0 := by
  have hr := radicand_ne_zero K xi
  let r := b^N / (radicand K xi)^k
  have hpow : ι₀ r = w^N := by
    unfold r
    rw [map_div₀, map_pow, map_pow, he, mul_pow, ← pow_mul U k N,
      Nat.mul_comm k N, pow_mul U N k, uCoordinate_pow,
      mul_div_cancel_right₀ _ (pow_ne_zero _ ((map_ne_zero ι₀).mpr hr))]
  have hrat : r ∈ algebraicClosure K (RatFunc K) := by
    apply (map_mem_algebraicClosure_iff (AdjoinRoot.ofAlgHom K
      (kummerPolynomial K xi N))).mp
    change ι₀ r ∈ algebraicClosure K E
    rw [hpow]
    exact pow_mem halg _
  obtain ⟨a,ha⟩ : ∃ a : K, r = RatFunc.C a := by
    by_contra h
    exact r.transcendental_of_ne_C h (mem_algebraicClosure_iff.mp hrat)
  by_contra hw
  have ha0 : a ≠ 0 := by
    intro h
    apply pow_ne_zero N hw
    rw [← hpow, ha, h, map_zero, map_zero]
  have eq : b^N = RatFunc.C a * (radicand K xi)^k :=
    (div_eq_iff (pow_ne_zero _ hr)).mp ha
  let v := RatFunc.polynomialValuationX K
  have hc : v (RatFunc.C a) = 1 := by
    change v (algebraMap K (RatFunc K) a) = 1
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]
    apply ((Polynomial.idealX K).valuation_eq_one_iff_notMem (K := RatFunc K)).mpr
    intro hmem
    exact (Polynomial.idealX K).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem
        ((isUnit_iff_ne_zero.mpr ha0).map (algebraMap K (Polynomial K))))
  have hv : v (radicand K xi) = WithZero.exp (-1 : ℤ) :=
    PaperIIClean.Step9.euler_value K xi
  have hvb := congrArg (fun x : RatFunc K => WithZero.log (v x)) eq
  rw [map_pow, map_mul, hc, one_mul, map_pow, hv, WithZero.log_pow,
      WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, nsmul_eq_mul, mul_neg_one] at hvb
  have div : N ∣ k := by
    have h := congrArg Int.natAbs hvb
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast] at h
    exact ⟨_,h.symm⟩
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hk div)

/-- The normalized Euler extension has no new algebraic constants.
The argument decomposes an algebraic element under the actual deck
group, applies the simple-zero obstruction to each nonzero label, and
uses the relative algebraic closure of K in K(x) for label zero. -/
theorem euler_constant_field [CharZero K] (z : K) (hz : IsPrimitiveRoot z N)
    (hn : 0 < N) : algebraicClosure K E = ⊥ := by
  apply bot_unique
  intro y hy
  let σ := fun j : ℕ => deckHom K xi N (z^j) (deck_power_root K N z hz.pow_eq_one j)
  let W := fun k : ℕ => ∑ j ∈ range N, algebraMap K E ((z^j)^k) * σ j y
  have mem (k : ℕ) : W k ∈ algebraicClosure K E := by
    unfold W
    refine (algebraicClosure K E).sum_mem ?_
    intro j _
    exact (algebraicClosure K E).mul_mem ((algebraicClosure K E).algebraMap_mem _)
      ((map_mem_algebraicClosure_iff (σ j)).mpr hy)
  have rational (k : ℕ) : ∃ b : RatFunc K, ι₀ b = W k * U^k := by
    obtain ⟨b,hb⟩ := euler_deck_sum_in_base K xi N z hz (y * U^k)
    refine ⟨b,hb.trans ?_⟩
    unfold W σ
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro j _
    rw [map_mul, map_pow, deckHom_u, mul_pow, ← map_pow]
    ring
  have zero (k : ℕ) (hk : k ∈ range N) (hne : k ≠ 0) : W k = 0 := by
    obtain ⟨b,hb⟩ := rational k
    exact euler_algebraic_mode_zero K xi N hn.ne' k (Nat.pos_of_ne_zero hne)
      (mem_range.mp hk) _ (mem k) b hb
  have sid : σ 0 = AlgHom.id K E := by
    apply AdjoinRoot.algHom_ext'
    · apply ratFunc_algHom_ext K
      exact deckHom_x K xi N (z^0) (deck_power_root K N z hz.pow_eq_one 0)
    · change σ 0 U = U
      unfold σ
      rw [deckHom_u, pow_zero, map_one, one_mul]
  have orth (j : ℕ) (hj : j ∈ range N) :
      (∑ k ∈ range N, algebraMap K E ((z^j)^k) * σ j y) =
        if j = 0 then (N : E) * y else 0 := by
    rw [← sum_mul, ← map_sum]
    by_cases h : j = 0
    · rw [if_pos h, h, sid]
      simp only [pow_zero,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,map_natCast,
        AlgHom.id_apply]
    · have nz : z^j ≠ 1 := fun hjz => (not_le_of_gt (mem_range.mp hj))
        (Nat.le_of_dvd (Nat.pos_of_ne_zero h) ((hz.pow_eq_one_iff_dvd j).mp hjz))
      have g := geom_sum_mul (z^j) N
      rw [← pow_mul, Nat.mul_comm j N, pow_mul, hz.pow_eq_one, one_pow, sub_self] at g
      rw [if_neg h, (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr nz), map_zero, zero_mul]
  have total : W 0 = (N : E) * y := by
    calc
      _ = ∑ k ∈ range N, W k :=
        (sum_eq_single_of_mem 0 (mem_range.mpr hn) zero).symm
      _ = _ := by
        unfold W
        rw [sum_comm, sum_congr rfl orth, sum_ite_eq', if_pos (mem_range.mpr hn)]
  obtain ⟨b,hb⟩ := rational 0
  rw [pow_zero, mul_one] at hb
  have halg : b ∈ algebraicClosure K (RatFunc K) := by
    apply (map_mem_algebraicClosure_iff (AdjoinRoot.ofAlgHom K
      (kummerPolynomial K xi N))).mp
    change ι₀ b ∈ algebraicClosure K E
    rw [hb]
    exact mem 0
  obtain ⟨c,hc⟩ : ∃ c : K, b = RatFunc.C c := by
    by_contra h
    exact b.transcendental_of_ne_C h (mem_algebraicClosure_iff.mp halg)
  rw [hc,total] at hb
  change algebraMap K E c = (N : E) * y at hb
  have hnE : (N : E) ≠ 0 := by
    intro h
    exact (Nat.cast_ne_zero.mpr hn.ne' : (N : K) ≠ 0)
      ((algebraMap K E).injective (by rw [map_natCast, h, map_zero]))
  have he : algebraMap K E (c / (N : K)) = y := by
    rw [map_div₀, map_natCast, hb, mul_comm, mul_div_cancel_right₀ _ hnE]
  rw [← he]
  exact (⊥ : IntermediateField K E).algebraMap_mem _

omit [Fact (Irreducible (kummerPolynomial K xi N))] in
/-- The cyclic-cover degree and constant-field properties hold at
every odd level over any characteristic-zero field containing μ_N.
In particular the irreducibility assumption is discharged here. -/
theorem odd_euler_cover_field [CharZero K] (z : K) (hz : IsPrimitiveRoot z N)
    (ho : Odd N) :
    letI : Fact (Irreducible (kummerPolynomial K xi N)) := by
      constructor
      unfold kummerPolynomial
      first
      | apply (irreducible_X_pow_sub_C_iff_forall_prime_of_odd ho).2
      | apply (X_pow_sub_C_irreducible_iff_forall_prime_of_odd ho).2
      intro p hp _ b
      exact PaperIIClean.Step9.euler_nonpower K xi p hp.two_le b
    IsGalois (RatFunc K) E ∧ IsCyclic (E ≃ₐ[RatFunc K] E) ∧
      Module.finrank (RatFunc K) E = N ∧ algebraicClosure K E = ⊥ := by
  have hn : 0 < N := by obtain ⟨m,hm⟩ := ho; omega
  letI : Fact (Irreducible (kummerPolynomial K xi N)) := by
    constructor
    unfold kummerPolynomial
    first
    | apply (irreducible_X_pow_sub_C_iff_forall_prime_of_odd ho).2
    | apply (X_pow_sub_C_irreducible_iff_forall_prime_of_odd ho).2
    intro p hp _ b
    exact PaperIIClean.Step9.euler_nonpower K xi p hp.two_le b
  obtain ⟨hgal,hcyc,hdeg⟩ := euler_cyclic_galois K xi N z hz hn
  exact ⟨hgal,hcyc,hdeg,euler_constant_field K xi N z hz hn⟩

end
end PaperIIExternal.NormalizedEuler

#print axioms PaperIIExternal.NormalizedEuler.euler_cyclic_galois
#print axioms PaperIIExternal.NormalizedEuler.euler_deck_sum_in_base
#print axioms PaperIIExternal.NormalizedEuler.euler_algebraic_mode_zero
#print axioms PaperIIExternal.NormalizedEuler.euler_constant_field
#print axioms PaperIIExternal.NormalizedEuler.odd_euler_cover_field

