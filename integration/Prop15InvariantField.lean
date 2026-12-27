import Prop15CyclicTransfer
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! The actual two-generator field of the quotient, before passing
to the anti-equivalence for normal projective curves. -/
namespace PaperIIExternal.NormalizedEuler
open PaperIIExternal.DicksonQuotient
noncomputable section
universe u
set_option maxHeartbeats 5000000
variable (K : Type u) [Field K] (xi : K) (k : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))]
local notation "EE" => EulerField K xi (2*k+1)

def dicksonInvariantField : IntermediateField K EE :=
  let u := uCoordinate K xi (2*k+1)
  let v := eulerHyperellipticV K xi (2*k+1)
  IntermediateField.adjoin K ({quotientZ u, quotientW u v k} : Set EE)

local notation "DD" => dicksonInvariantField K xi k

theorem dicksonInvariantField_finiteType : Algebra.EssFiniteType K DD := by
  apply IntermediateField.essFiniteType_iff.mpr
  unfold dicksonInvariantField
  exact IntermediateField.fg_adjoin_of_finite (Set.finite_insert _ (Set.finite_singleton _))

variable [CharZero K]

theorem dicksonInvariantField_degree (hx : xi ≠ 0) :
    Module.finrank DD EE = 2 :=
  (actual_euler_fixed_field K xi k hx).1

theorem dicksonInvariantField_trdeg (hx : xi ≠ 0) :
    Algebra.trdeg K DD = Algebra.trdeg K EE := by
  letI : Module.Finite DD EE := Module.finite_of_finrank_pos
    (by rw [dicksonInvariantField_degree K xi k hx]; decide)
  letI : Algebra.IsAlgebraic DD EE := inferInstance
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K DD
  have h : IsTranscendenceBasis K (algebraMap DD EE ∘ ((↑) : s → DD)) :=
    hs.algebraMap_comp
  exact hs.cardinalMk_eq_trdeg.symm.trans h.cardinalMk_eq_trdeg

theorem dicksonInvariantField_inclusion_fixed (hx : xi ≠ 0) :
    (inversionHom K xi (2*k+1) hx).comp (dicksonInvariantField K xi k).val = (dicksonInvariantField K xi k).val := by
  apply AlgHom.ext
  intro y
  exact ((actual_euler_fixed_field K xi k hx).2.1 y.val).mpr y.property

end
end PaperIIExternal.NormalizedEuler
#print axioms PaperIIExternal.NormalizedEuler.dicksonInvariantField
#print axioms PaperIIExternal.NormalizedEuler.dicksonInvariantField_finiteType
#print axioms PaperIIExternal.NormalizedEuler.dicksonInvariantField_degree
#print axioms PaperIIExternal.NormalizedEuler.dicksonInvariantField_trdeg
#print axioms PaperIIExternal.NormalizedEuler.dicksonInvariantField_inclusion_fixed
