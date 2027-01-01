import NormalizedEulerInvolution
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Cyclic transfer on the actual Kummer function field. The input
primitive root is over a splitting field. This sum acts on functions. -/
namespace PaperIIExternal.NormalizedEuler
open Polynomial
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (n p : ℕ)
local notation "F" => EulerField K xi n
local notation "E" => EulerField K xi (n*p)
local notation "U" => uCoordinate K xi (n*p)
variable [Fact (Irreducible (kummerPolynomial K xi n))]
  [Fact (Irreducible (kummerPolynomial K xi (n*p)))]

theorem old_root :
    Polynomial.eval₂ (AdjoinRoot.ofAlgHom K (kummerPolynomial K xi (n*p))).toRingHom
      (U^p) (kummerPolynomial K xi n) = 0 := by
  change ((X : Polynomial (RatFunc K))^n - C (radicand K xi)).eval₂
    (AdjoinRoot.ofAlgHom K (kummerPolynomial K xi (n*p))).toRingHom (U^p) = 0
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ← pow_mul, Nat.mul_comm p n]
  exact sub_eq_zero.mpr (uCoordinate_pow K xi (n*p))

def oldPull : F →ₐ[K] E :=
  AdjoinRoot.liftAlgHom (kummerPolynomial K xi n)
    (AdjoinRoot.ofAlgHom K (kummerPolynomial K xi (n*p))) (U^p) (old_root K xi n p)

theorem oldPull_u :
    oldPull K xi n p (uCoordinate K xi n) = U^p :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem oldPull_coeff (c : RatFunc K) :
    oldPull K xi n p (AdjoinRoot.of (kummerPolynomial K xi n) c) =
      AdjoinRoot.of (kummerPolynomial K xi (n*p)) c := by
  unfold oldPull
  set_option backward.isDefEq.respectTransparency false in
    rw [AdjoinRoot.liftAlgHom_of]
  rfl

theorem oldPull_x :
    oldPull K xi n p (xCoordinate K xi n) = xCoordinate K xi (n*p) :=
  oldPull_coeff K xi n p RatFunc.X

theorem oldPull_inversion (hxi : xi ≠ 0) :
    (inversionHom K xi (n*p) hxi).comp (oldPull K xi n p) =
      (oldPull K xi n p).comp (inversionHom K xi n hxi) := by
  apply AdjoinRoot.algHom_ext'
  · apply ratFunc_algHom_ext K
    change inversionHom K xi (n*p) hxi (oldPull K xi n p (xCoordinate K xi n)) =
      oldPull K xi n p (inversionHom K xi n hxi (xCoordinate K xi n))
    rw [oldPull_x, inversionHom_x, inversionHom_x, map_inv₀, map_mul,
      AlgHom.commutes, oldPull_x]
  · change inversionHom K xi (n*p) hxi (oldPull K xi n p (uCoordinate K xi n)) =
      oldPull K xi n p (inversionHom K xi n hxi (uCoordinate K xi n))
    rw [oldPull_u, map_pow, inversionHom_u, inversionHom_u, map_inv₀, oldPull_u, inv_pow]

theorem oldPull_fixed_iff (hxi : xi ≠ 0) (y : F) :
    inversionHom K xi (n*p) hxi (oldPull K xi n p y) = oldPull K xi n p y ↔
    inversionHom K xi n hxi y = y := by
  have e : inversionHom K xi (n*p) hxi (oldPull K xi n p y) =
      oldPull K xi n p (inversionHom K xi n hxi y) :=
    DFunLike.congr_fun (oldPull_inversion K xi n p hxi) y
  rw [e]
  constructor
  · intro h
    exact (oldPull K xi n p).injective h
  · intro h
    exact congrArg (oldPull K xi n p) h

variable (z : K) (hz : IsPrimitiveRoot z p)

theorem cyclic_power (j : ℕ) (h : IsPrimitiveRoot z p) : (z^j)^(n*p) = 1 := by
  rw [Nat.mul_comm n p, pow_mul, ← pow_mul z j p, Nat.mul_comm j p, pow_mul z p j, h.pow_eq_one,
    one_pow, one_pow]

include hz
def cyclicSum (y : E) : E :=
  ∑ j ∈ Finset.range p, deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz) y

theorem deck_oldPull (j : ℕ) (y : F) :
    deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz) (oldPull K xi n p y) =
      oldPull K xi n p y := by
  let d := deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz)
  have eq : d.comp (oldPull K xi n p) = oldPull K xi n p := by
    apply AdjoinRoot.algHom_ext'
    · apply ratFunc_algHom_ext K
      change d (oldPull K xi n p (xCoordinate K xi n)) = oldPull K xi n p (xCoordinate K xi n)
      rw [oldPull_x]
      exact deckHom_x K xi (n*p) _ _
    · change d (oldPull K xi n p (uCoordinate K xi n)) = oldPull K xi n p (uCoordinate K xi n)
      unfold d
      rw [oldPull_u, map_pow, deckHom_u, mul_pow, ← map_pow, ← pow_mul,
        Nat.mul_comm j p, pow_mul, hz.pow_eq_one, one_pow, map_one, one_mul]
  exact DFunLike.congr_fun eq y

theorem cyclicSum_oldPull (y : F) :
    cyclicSum K xi n p z hz (oldPull K xi n p y) = (p : E) * oldPull K xi n p y := by
  simp only [cyclicSum, deck_oldPull K xi n p z hz, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem cyclicSum_monomial (c : RatFunc K) (m : ℕ) :
    let v := AdjoinRoot.of (kummerPolynomial K xi (n*p)) c * U^m
    cyclicSum K xi n p z hz v = if p ∣ m then (p : E) * v else 0 := by
  let v := AdjoinRoot.of (kummerPolynomial K xi (n*p)) c * U^m
  change cyclicSum K xi n p z hz v = if p ∣ m then (p : E) * v else 0
  have eq : cyclicSum K xi n p z hz v =
      algebraMap K E (∑ j ∈ Finset.range p, (z^m)^j) * v := by
    rw [map_sum, Finset.sum_mul]
    unfold cyclicSum
    refine Finset.sum_congr rfl ?_
    intro j _
    have hc : deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz)
        (AdjoinRoot.of (kummerPolynomial K xi (n*p)) c) =
        AdjoinRoot.of (kummerPolynomial K xi (n*p)) c := by
      unfold deckHom
      set_option backward.isDefEq.respectTransparency false in
        rw [AdjoinRoot.liftAlgHom_of]
      rfl
    unfold v
    rw [map_mul, hc, map_pow, deckHom_u, mul_pow, ← map_pow, ← pow_mul z j m,
      Nat.mul_comm j m, pow_mul]
    ring
  rw [eq]
  split
  next hm => simp [((hz.pow_eq_one_iff_dvd m).2 hm)]
  next hm =>
    have hne := mt (hz.pow_eq_one_iff_dvd m).mp hm
    have h : (∑ j ∈ Finset.range p, (z^m)^j) = 0 := by
      apply (mul_eq_zero.mp (show (∑ j ∈ Finset.range p, (z^m)^j) * (z^m-1) = 0 by
        rw [geom_sum_mul, ← pow_mul, Nat.mul_comm m p, pow_mul, hz.pow_eq_one,
          one_pow, sub_self])).resolve_right (sub_ne_zero.mpr hne)
    rw [h, map_zero, zero_mul]

theorem cyclicSum_in_old (y : E) :
    ∃ b : F, oldPull K xi n p b = cyclicSum K xi n p z hz y := by
  refine AdjoinRoot.induction_on (kummerPolynomial K xi (n*p)) y ?_
  intro f
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b, ?_⟩
    rw [map_add, ha, hb]
    simp only [cyclicSum, map_add, Finset.sum_add_distrib]
  | monomial m c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    change ∃ b : F, oldPull K xi n p b = cyclicSum K xi n p z hz
      (AdjoinRoot.of (kummerPolynomial K xi (n*p)) c * U^m)
    rw [cyclicSum_monomial K xi n p z hz c m]
    split
    next hm =>
      obtain ⟨l,rfl⟩ := hm
      refine ⟨(p : F) * (AdjoinRoot.of (kummerPolynomial K xi n) c *
        uCoordinate K xi n ^ l), ?_⟩
      rw [map_mul, map_natCast, map_mul, oldPull_coeff, map_pow, oldPull_u, pow_mul]
    next => exact ⟨0, map_zero _⟩

theorem cyclic_invariants_eq_old [CharZero K] (hp : 0 < p) (y : E) :
    (∀ j : ℕ, deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz) y = y) ↔
      ∃ b : F, oldPull K xi n p b = y := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := cyclicSum_in_old K xi n p z hz y
    have e : cyclicSum K xi n p z hz y = (p : E) * y := by
      simp only [cyclicSum, h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hE : (p : E) ≠ 0 := by
      intro he
      exact hK ((algebraMap K E).injective (by rw [map_natCast, he, map_zero]))
    refine ⟨b / (p : F), ?_⟩
    rw [map_div₀, map_natCast, hb, e, mul_comm (p : E) y, mul_div_cancel_right₀ _ hE]
  · rintro ⟨b, rfl⟩ j
    exact deck_oldPull K xi n p z hz j b

/-! Multiplicative cyclic transfer in the actual Euler function field.
The fixed-field descent below is not yet the determinant-norm comparison
on the chart algebra or the global Picard norm. -/

theorem cyclicDeck_comp (i j : ℕ) (y : E) :
    deckHom K xi (n*p) (z^i) (cyclic_power K n p z i hz)
      (deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz) y) =
    deckHom K xi (n*p) (z^(j+i)) (cyclic_power K n p z (j+i) hz) y := by
  let d := fun k : ℕ => deckHom K xi (n*p) (z^k) (cyclic_power K n p z k hz)
  have h : (d i).comp (d j) = d (j+i) := by
    apply AdjoinRoot.algHom_ext'
    · apply ratFunc_algHom_ext K
      change d i (d j (xCoordinate K xi (n*p))) = d (j+i) (xCoordinate K xi (n*p))
      simp only [d, deckHom_x]
    · change d i (d j U) = d (j+i) U
      simp only [d, deckHom_u, map_mul, AlgHom.commutes]
      rw [← mul_assoc, ← map_mul, ← pow_add]
  exact DFunLike.congr_fun h y

theorem cyclicDeck_zero (y : E) :
    deckHom K xi (n*p) (z^0) (cyclic_power K n p z 0 hz) y = y := by
  let d := deckHom K xi (n*p) (z^0) (cyclic_power K n p z 0 hz)
  have h : d = AlgHom.id K E := by
    apply AdjoinRoot.algHom_ext'
    · apply ratFunc_algHom_ext K
      change d (xCoordinate K xi (n*p)) = xCoordinate K xi (n*p)
      exact deckHom_x K xi (n*p) _ _
    · change d U = U
      simp only [d, deckHom_u, pow_zero, map_one, one_mul]
  exact DFunLike.congr_fun h y

def cyclicProduct (y : E) : E :=
  ∏ j ∈ Finset.range p, deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz) y

theorem cyclicProduct_oldPull (y : F) :
    cyclicProduct K xi n p z hz (oldPull K xi n p y) =
      (oldPull K xi n p y)^p := by
  simp only [cyclicProduct, deck_oldPull K xi n p z hz, Finset.prod_const,
    Finset.card_range]

theorem cyclicProduct_fixed (hp : 0 < p) (y : E) (j : ℕ) :
    deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz)
      (cyclicProduct K xi n p z hz y) = cyclicProduct K xi n p z hz y := by
  let d := fun k : ℕ => deckHom K xi (n*p) (z^k) (cyclic_power K n p z k hz)
  let f := fun k : ℕ => d k y
  let w := cyclicProduct K xi n p z hz y
  have hw : w = ∏ k ∈ Finset.range p, f k := rfl
  have hperiod : f p = f 0 := by
    have he : d p = d 0 := by
      apply AdjoinRoot.algHom_ext'
      · apply ratFunc_algHom_ext K
        change d p (xCoordinate K xi (n*p)) = d 0 (xCoordinate K xi (n*p))
        simp only [d, deckHom_x]
      · change d p U = d 0 U
        simp only [d, deckHom_u, hz.pow_eq_one, pow_zero]
    exact DFunLike.congr_fun he y
  have hgen : d 1 w = w := by
    let m := p - 1
    have hm : m + 1 = p := by omega
    calc
      d 1 w = ∏ k ∈ Finset.range p, f (k+1) := by
        rw [hw, map_prod]
        apply Finset.prod_congr rfl
        intro k _
        exact cyclicDeck_comp K xi n p z hz 1 k y
      _ = ∏ k ∈ Finset.range (m+1), f (k+1) := by rw [hm]
      _ = (∏ k ∈ Finset.range m, f (k+1)) * f (m+1) :=
        Finset.prod_range_succ (fun k => f (k+1)) m
      _ = (∏ k ∈ Finset.range m, f (k+1)) * f 0 := by rw [hm, hperiod]
      _ = ∏ k ∈ Finset.range (m+1), f k := (Finset.prod_range_succ' f m).symm
      _ = w := by rw [hm, ← hw]
  change d j w = w
  induction j with
  | zero => exact cyclicDeck_zero K xi n p z hz w
  | succ j ih =>
    calc
      d (j+1) w = d 1 (d j w) := (cyclicDeck_comp K xi n p z hz 1 j w).symm
      _ = w := by rw [ih, hgen]

theorem cyclicProduct_in_old [CharZero K] (hp : 0 < p) (y : E) :
    ∃ b : F, oldPull K xi n p b = cyclicProduct K xi n p z hz y :=
  (cyclic_invariants_eq_old K xi n p z hz hp _).mp
    (fun j => cyclicProduct_fixed K xi n p z hz hp y j)

end
end PaperIIExternal.NormalizedEuler

#print axioms PaperIIExternal.NormalizedEuler.old_root
#print axioms PaperIIExternal.NormalizedEuler.oldPull
#print axioms PaperIIExternal.NormalizedEuler.oldPull_u
#print axioms PaperIIExternal.NormalizedEuler.oldPull_coeff
#print axioms PaperIIExternal.NormalizedEuler.oldPull_x
#print axioms PaperIIExternal.NormalizedEuler.oldPull_inversion
#print axioms PaperIIExternal.NormalizedEuler.oldPull_fixed_iff
#print axioms PaperIIExternal.NormalizedEuler.cyclic_power
#print axioms PaperIIExternal.NormalizedEuler.cyclicSum
#print axioms PaperIIExternal.NormalizedEuler.deck_oldPull
#print axioms PaperIIExternal.NormalizedEuler.cyclicSum_oldPull
#print axioms PaperIIExternal.NormalizedEuler.cyclicSum_monomial
#print axioms PaperIIExternal.NormalizedEuler.cyclicSum_in_old
#print axioms PaperIIExternal.NormalizedEuler.cyclic_invariants_eq_old
#print axioms PaperIIExternal.NormalizedEuler.cyclicDeck_comp
#print axioms PaperIIExternal.NormalizedEuler.cyclicDeck_zero
#print axioms PaperIIExternal.NormalizedEuler.cyclicProduct
#print axioms PaperIIExternal.NormalizedEuler.cyclicProduct_oldPull
#print axioms PaperIIExternal.NormalizedEuler.cyclicProduct_fixed
#print axioms PaperIIExternal.NormalizedEuler.cyclicProduct_in_old
