import PaperIIClean.FinalNormalization5Integrated
import Mathlib.LinearAlgebra.Trace

/-! #5: the trace input is on a specified representation and Frobenius
element rather than an unrelated scalar. Construct both generator
alignments from the character of exact order N. GPRV's geometric
realization and its Frobenius theorem still require actual instantiation. -/
namespace PaperIIClean.Manuscript.Normalization
open scoped BigOperators
noncomputable section
variable {F E G V : Type*} [Field F] [Fintype F] [Field E] [Group G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]

theorem trace_from_prescribed_order_character
    [HasEnoughRootsOfUnity E (Monoid.exponent Fˣ)]
    [NeZero (Fintype.card F - 1)] [Fintype (MulChar F E)]
    (chi : MulChar F E) (N m : ℕ) (hchi : orderOf chi = N)
    (psi : AddChar F E) (hpsi : psi ≠ 1) (x : F)
    (rho : Representation E G V) (fr : G)
    (hGPRV : ∀ (e : Multiplicative (ZMod (Fintype.card F - 1)) ≃* MulChar F E)
      (u : (ZMod (Fintype.card F - 1))ˣ),
      e (Multiplicative.ofAdd (((Fintype.card F - 1)/N : ℕ) :
        ZMod (Fintype.card F - 1))) = chi →
      e (Multiplicative.ofAdd ((u : ZMod (Fintype.card F - 1)) *
        (((Fintype.card F - 1)/N : ℕ) : ZMod (Fintype.card F - 1)))) = chi⁻¹ →
      LinearMap.trace E V (rho fr) =
        gprvSymmetricSum (Fintype.card F - 1) e u
          ((m*((Fintype.card F - 1)/N) : ℕ) : ZMod (Fintype.card F - 1)) psi x) :
    mccarthySymmetricSum (Fintype.card F - 1) (chi^m) psi x =
      LinearMap.trace E V (rho fr) := by
  obtain ⟨e,hd,he⟩ := finite_field_prescribed_character_alignment chi N hchi
  let u : (ZMod (Fintype.card F - 1))ˣ := -1
  have hu : e (Multiplicative.ofAdd ((u : ZMod (Fintype.card F - 1)) *
        (((Fintype.card F - 1)/N : ℕ) : ZMod (Fintype.card F - 1)))) =
      (e (Multiplicative.ofAdd (((Fintype.card F - 1)/N : ℕ) :
        ZMod (Fintype.card F - 1))))⁻¹ := by
    change e (Multiplicative.ofAdd ((-1 : ZMod (Fintype.card F - 1)) * _)) = _
    rw [neg_one_mul]
    exact map_inv e _
  have ht := hGPRV e u he (hu.trans (congrArg Inv.inv he))
  exact specialized_trace_comparison (Fintype.card F - 1) N m e u chi he hu
    psi hpsi (LinearMap.trace E V (rho fr)) x ht

end
end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.trace_from_prescribed_order_character
