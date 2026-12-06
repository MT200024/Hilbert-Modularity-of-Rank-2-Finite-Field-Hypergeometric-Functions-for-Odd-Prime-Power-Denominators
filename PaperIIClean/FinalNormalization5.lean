import PaperIIClean.PrescribedResidue5
import PaperIIClean.Correspondence5

/-! #5: apply the inverse-generator sum identity to the trace from the
precise GPRV convention. The trace value is an explicit literature input;
its actual geometric Frobenius identification remains to be instantiated. -/
namespace PaperIIClean.Manuscript.Normalization
open scoped BigOperators
noncomputable section
variable {F E : Type*} [Field F] [Fintype F] [Field E]

theorem normalized_trace_from_inverse_generator (Q : ℕ) [NeZero Q]
    [Fintype (MulChar F E)]
    (e : Multiplicative (ZMod Q) ≃* MulChar F E)
    (u : (ZMod Q)ˣ) (h : ZMod Q)
    (hu : e (Multiplicative.ofAdd ((u : ZMod Q)*h)) =
      (e (Multiplicative.ofAdd h))⁻¹)
    (psi : AddChar F E) (x : F) (trace : E)
    (hGPRV : trace =
      gaussSum Q (fun j => _root_.gaussSum
        (e (Multiplicative.ofAdd ((u : ZMod Q)*j))) psi)
        (fun j => (e (Multiplicative.ofAdd ((u : ZMod Q)*j))) x) h (-h)) :
    trace = -(1/(Q : E)) * ∑ A : MulChar F E,
        (_root_.gaussSum (A * e (Multiplicative.ofAdd h)) psi *
         _root_.gaussSum (A * e (Multiplicative.ofAdd (-h))) psi *
         (_root_.gaussSum A⁻¹ psi)^2) /
        (_root_.gaussSum (e (Multiplicative.ofAdd h)) psi *
         _root_.gaussSum (e (Multiplicative.ofAdd (-h))) psi) * A x := by
  rw [hGPRV]
  exact inverse_character_generator_comparison Q e u h hu psi x
end
end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.normalized_trace_from_inverse_generator
