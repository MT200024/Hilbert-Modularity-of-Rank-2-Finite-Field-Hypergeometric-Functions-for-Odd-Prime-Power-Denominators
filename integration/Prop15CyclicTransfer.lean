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
