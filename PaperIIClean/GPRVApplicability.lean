import PaperIIClean.GPRVParameters
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Units

/-!
# Paper II: initial formalization of `lem:GPRV-applicability`

This file proves the **arithmetic stabilizer calculation** from the manuscript
using the actual unit group `(ZMod N)ˣ` and the existing parameter interface.

It does **not** yet prove the entire manuscript lemma: the definitions and full
conditions of GPRV genericity and `(Irr)`, the identification of the Galois fixed
field with `ℚ(ζ_N)^+`, and the application of GPRV Theorem 9.2 still need to be
formalized and checked.

No `sorry`, `admit`, or new axioms are used.
-/

namespace PaperIIClean

/-- The actual numerator `m` is coprime to the entire prime-power
    denominator `N = p^a`, not just to `p`. -/
theorem Parameters.m_coprime_N (d : Parameters) : Nat.Coprime d.m d.N := by
  change Nat.Coprime d.m (d.p ^ d.a)
  have ha : 0 < d.a :=
    lt_of_lt_of_le (by decide : 0 < 1) d.a_positive
  exact (Nat.coprime_pow_right_iff ha d.m d.p).2 d.m_coprime_p

/-- The actual numerator, regarded as a unit modulo the denominator. -/
def Parameters.mUnit (d : Parameters) : (ZMod d.N)ˣ :=
  ZMod.unitOfCoprime d.m d.m_coprime_N

/-- The unit associated to `m` really represents `m (mod N)`. -/
theorem Parameters.mUnit_coe (d : Parameters) :
    ((d.mUnit : (ZMod d.N)ˣ) : ZMod d.N) = (d.m : ZMod d.N) := by
  simp [Parameters.mUnit]

/-- A unit stabilizes the unordered upper pair `{m,-m}` exactly when
it sends the first element to one of its two elements. Multiplication by
units automatically respects negation. -/
def StabilizesShiftedTop {N : ℕ} (u m : (ZMod N)ˣ) : Prop :=
  u * m = m ∨ u * m = -m

/-- Cancellation by the unit `m` shows that the only stabilizers of
`{m,-m}` are `+1` and `-1`. -/
theorem stabilizesShiftedTop_iff {N : ℕ} (u m : (ZMod N)ˣ) :
    StabilizesShiftedTop u m ↔ u = 1 ∨ u = -1 := by
  unfold StabilizesShiftedTop
  constructor
  · intro h
    rcases h with h | h
    · left
      have h' : u * m = (1 : (ZMod N)ˣ) * m := by
        simpa only [one_mul] using h
      exact mul_right_cancel h'
    · right
      have h' : u * m = (-1 : (ZMod N)ˣ) * m := by
        simpa only [neg_one_mul] using h
      exact mul_right_cancel h'
  · intro h
    rcases h with h | h
    · subst u
      exact Or.inl (one_mul m)
    · subst u
      exact Or.inr (neg_one_mul m)

/-- The stabilizer as an actual subset of `(ZMod N)ˣ`. -/
def shiftedTopStabilizer {N : ℕ} (m : (ZMod N)ˣ) : Set ((ZMod N)ˣ) :=
  {u | StabilizesShiftedTop u m}

/-- Exact set identity for the multiplicative stabilizer. -/
theorem shiftedTopStabilizer_eq {N : ℕ} (m : (ZMod N)ˣ) :
    shiftedTopStabilizer m = ({1, -1} : Set ((ZMod N)ˣ)) := by
  ext u
  simpa only [shiftedTopStabilizer, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff] using
    (stabilizesShiftedTop_iff u m)

/-- The stabilizer computation for the actual prime-power data of Paper II. -/
theorem Parameters.shiftedTopStabilizer_eq (d : Parameters) :
    shiftedTopStabilizer d.mUnit =
      ({1, -1} : Set ((ZMod d.N)ˣ)) := by
  exact _root_.PaperIIClean.shiftedTopStabilizer_eq d.mUnit

/-- Every multiplicative unit fixes the lower shifted parameter zero. -/
theorem shiftedLowerZero_fixed {N : ℕ} (u : (ZMod N)ˣ) :
    (u : ZMod N) * 0 = 0 := by
  simp

end PaperIIClean
