import Prop15CyclicTransfer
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


set_option maxHeartbeats 5000000
variable (z : K) (hz : IsPrimitiveRoot z p)
include hz

theorem cyclicSum_independent (w : K) (hw : IsPrimitiveRoot w p) (y : E) :
    cyclicSum K xi n p z hz y = cyclicSum K xi n p w hw y := by
  refine AdjoinRoot.induction_on (kummerPolynomial K xi (n*p)) y ?_
  intro f
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [cyclicSum, map_add, Finset.sum_add_distrib] at hf hg ⊢
    rw [hf,hg]
  | monomial m c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact (cyclicSum_monomial K xi n p z hz c m).trans
      (cyclicSum_monomial K xi n p w hw c m).symm

theorem cyclicSum_inversion (hn : n ≠ 0) (hp : p ≠ 0) (hx : xi ≠ 0) (y : E) :
    inversionHom K xi (n*p) hx (cyclicSum K xi n p z hz y) =
      cyclicSum K xi n p z hz (inversionHom K xi (n*p) hx y) := by
  have hz0 : z ≠ 0 := by
    intro he
    have h := hz.pow_eq_one
    rw [he,zero_pow hp] at h
    exact zero_ne_one h
  have hw : IsPrimitiveRoot z⁻¹ p := hz.inv
  refine Eq.trans ?_ (cyclicSum_independent K xi n p z⁻¹ hw z hz _)
  unfold cyclicSum
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have e := DFunLike.congr_fun (deckHom_involution_intertwines K xi (n*p)
    (z^j) (cyclic_power K n p z j hz) (pow_ne_zero j hz0)
    (mul_ne_zero hn hp) hx) y
  simp only [AlgHom.comp_apply] at e
  simpa only [inv_pow] using e

theorem fixed_trace_unique (hn : n ≠ 0) (hp : p ≠ 0) (hx : xi ≠ 0)
    (y : E) (hy : inversionHom K xi (n*p) hx y = y) :
    ∃! b : F, inversionHom K xi n hx b = b ∧
      oldPull K xi n p b = cyclicSum K xi n p z hz y := by
  obtain ⟨b,hb⟩ := cyclicSum_in_old K xi n p z hz y
  refine ⟨b, ⟨(oldPull_fixed_iff K xi n p hx b).mp ?_,hb⟩, ?_⟩
  · rw [hb, cyclicSum_inversion K xi n p z hz hn hp hx,hy]
  · intro a ha
    exact (oldPull K xi n p).injective (ha.2.trans hb.symm)
end
end PaperIIExternal.NormalizedEuler
#print axioms PaperIIExternal.NormalizedEuler.cyclicSum_independent
#print axioms PaperIIExternal.NormalizedEuler.cyclicSum_inversion
#print axioms PaperIIExternal.NormalizedEuler.fixed_trace_unique
