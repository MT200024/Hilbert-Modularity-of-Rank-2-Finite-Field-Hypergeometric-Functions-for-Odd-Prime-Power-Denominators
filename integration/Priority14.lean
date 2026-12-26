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

end
end PaperIIExternal.NormalizedEuler
#print axioms PaperIIExternal.NormalizedEuler.deck_power_root
#print axioms PaperIIExternal.NormalizedEuler.deck_over_x
#print axioms PaperIIExternal.NormalizedEuler.deck_over_x_classification

#print axioms PaperIIExternal.NormalizedEuler.branch_values
#print axioms PaperIIExternal.NormalizedEuler.chart_equation
#print axioms PaperIIExternal.NormalizedEuler.rotation_fixed_points
