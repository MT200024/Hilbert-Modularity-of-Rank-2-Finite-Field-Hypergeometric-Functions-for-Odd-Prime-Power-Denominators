import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

/-!
Paper II, manuscript Lemma 2.7 (register #8, lem:GPRV-frob-convention).

Actual q-power automorphisms of algebraic extensions of finite fields,
the contravariant pullback convention, transport under an intertwining
linear equivalence, and the alternating trace calculation.

This is a component proof, not a construction of etale cohomology.
The identification of the pullback with the Euler curve's cohomology,
smooth proper base change, the Lefschetz trace formula, and the GPRV
operator comparison remain explicit literature correspondence inputs.
-/

namespace PaperIIClean.Manuscript.FrobeniusConvention
noncomputable section

variable (k L : Type*) [Field k] [Fintype k] [Field L]
  [Algebra k L] [Algebra.IsAlgebraic k L]

/-- Actual arithmetic Frobenius on an algebraic extension of a finite field. -/
def arithmeticFrobenius : L ≃ₐ[k] L :=
  FiniteField.frobeniusAlgEquivOfAlgebraic k L

/-- Geometric Frobenius is its inverse. -/
def geometricFrobenius : L ≃ₐ[k] L :=
  (arithmeticFrobenius k L)⁻¹

theorem arithmetic_apply (x : L) :
    arithmeticFrobenius k L x = x ^ Fintype.card k := by
  exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic k L) x

theorem arithmetic_power_apply (j : ℕ) (x : L) :
    (arithmeticFrobenius k L ^ j) x = x ^ (Fintype.card k ^ j) := by
  rw [arithmeticFrobenius, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

theorem arithmetic_fixed_iff (j : ℕ) (x : L) :
    (arithmeticFrobenius k L ^ j) x = x ↔
      x ^ (Fintype.card k ^ j) = x := by
  rw [arithmetic_power_apply]

theorem geometric_after_arithmetic (x : L) :
    geometricFrobenius k L (arithmeticFrobenius k L x) = x := by
  exact (arithmeticFrobenius k L).symm_apply_apply x

theorem arithmetic_after_geometric (x : L) :
    arithmeticFrobenius k L (geometricFrobenius k L x) = x := by
  exact (arithmeticFrobenius k L).apply_symm_apply x

section Pullback

variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W]

/-- A contravariant pullback gives a covariant representation by inversion.
The composition law is the explicit functoriality input. -/
def actionOfPullback (P : (L ≃ₐ[k] L) → (V ≃ₗ[E] V))
    (hone : P 1 = 1) (hmul : ∀ g h, P (g * h) = P h * P g) :
    (L ≃ₐ[k] L) →* (V ≃ₗ[E] V) where
  toFun g := P g⁻¹
  map_one' := by simpa only [inv_one] using hone
  map_mul' := by
    intro g h
    rw [mul_inv_rev, hmul]

/-- With contravariant functoriality, the q-power pullback is the
geometric, rather than arithmetic, Galois action. -/
theorem geometric_action_is_arithmetic_pullback
    (P : (L ≃ₐ[k] L) → (V ≃ₗ[E] V))
    (hone : P 1 = 1) (hmul : ∀ g h, P (g * h) = P h * P g) :
    actionOfPullback k L P hone hmul (geometricFrobenius k L) =
      P (arithmeticFrobenius k L) := by
  change P (((arithmeticFrobenius k L)⁻¹)⁻¹) = P (arithmeticFrobenius k L)
  rw [inv_inv]

/-- Transport the convention through an equivariant comparison of
generic and special fibres. The comparison itself is a cited input. -/
theorem transport_geometric_action
    (P : (L ≃ₐ[k] L) → (V ≃ₗ[E] V))
    (hone : P 1 = 1) (hmul : ∀ g h, P (g * h) = P h * P g)
    (rho : (L ≃ₐ[k] L) →* (W ≃ₗ[E] W)) (e : W ≃ₗ[E] V)
    (he : ∀ g x, e (rho g x) = actionOfPullback k L P hone hmul g (e x))
    (x : W) :
    e (rho (geometricFrobenius k L) x) =
      P (arithmeticFrobenius k L) (e x) := by
  rw [he, geometric_action_is_arithmetic_pullback]

/-- A commuting deck transformation preserves its eigenspace under
the arithmetic pullback; use after checking actual deck equivariance. -/
theorem deck_eigenspace_preserved
    (P : (L ≃ₐ[k] L) → (V ≃ₗ[E] V)) (deck : V ≃ₗ[E] V)
    (hcomm : ∀ v, deck (P (arithmeticFrobenius k L) v) =
      P (arithmeticFrobenius k L) (deck v))
    (c : E) (v : V) (hv : deck v = c • v) :
    deck (P (arithmeticFrobenius k L) v) =
      c • P (arithmeticFrobenius k L) v := by
  rw [hcomm, hv, map_smul]

end Pullback

/-- The trace consequence of the smooth proper curve Lefschetz formula.
The geometric cohomology trace statements remain explicit inputs. -/
theorem h1_trace_of_point_count {E : Type*} [Field E]
    (q j points : ℕ) (tr0 tr1 tr2 : E)
    (h0 : tr0 = 1) (h2 : tr2 = (q : E)^j)
    (hL : (points : E) = tr0 - tr1 + tr2) :
    tr1 = (q : E)^j + 1 - (points : E) := by
  rw [h0, h2] at hL
  linear_combination hL

end
end PaperIIClean.Manuscript.FrobeniusConvention

#print axioms PaperIIClean.Manuscript.FrobeniusConvention.arithmeticFrobenius
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.geometricFrobenius
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.arithmetic_apply
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.arithmetic_power_apply
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.arithmetic_fixed_iff
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.geometric_after_arithmetic
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.arithmetic_after_geometric
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.actionOfPullback
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.geometric_action_is_arithmetic_pullback
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.transport_geometric_action
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.deck_eigenspace_preserved
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.h1_trace_of_point_count
