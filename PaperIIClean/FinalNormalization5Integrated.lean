import PaperIIClean.FinalNormalization5

/-! Proposition #5. Separate the specialized GPRV and McCarthy
definitions, with the actual lower Gauss normalization. The external
geometric trace input is deliberately kept separate from the sum identity. -/
namespace PaperIIClean.Manuscript.Normalization
open scoped BigOperators
noncomputable section
variable {F E : Type*} [Field F] [Fintype F] [Field E]

def mccarthySymmetricSum (Q : ℕ) [Fintype (MulChar F E)]
    (A : MulChar F E) (psi : AddChar F E) (x : F) : E :=
  -(1/(Q : E)) * ∑ B : MulChar F E,
    (_root_.gaussSum (B * A) psi *
     _root_.gaussSum (B * A⁻¹) psi *
     (_root_.gaussSum B⁻¹ psi)^2) /
    (_root_.gaussSum A psi * _root_.gaussSum A⁻¹ psi) * B x

def gprvSymmetricSum (Q : ℕ) [NeZero Q]
    (e : Multiplicative (ZMod Q) ≃* MulChar F E)
    (u : (ZMod Q)ˣ) (h : ZMod Q) (psi : AddChar F E) (x : F) : E :=
  gaussSum Q (fun j => _root_.gaussSum
    (e (Multiplicative.ofAdd ((u : ZMod Q)*j))) psi)
    (fun j => (e (Multiplicative.ofAdd ((u : ZMod Q)*j))) x) h (-h) /
    (_root_.gaussSum (1 : MulChar F E) psi)^2

/-- Formula (34) with the inverse-character convention of Definition
6.3 and the prescribed positive residue character. -/
theorem specialized_gprv_eq_mccarthy (Q N m : ℕ) [NeZero Q]
    [Fintype (MulChar F E)]
    (e : Multiplicative (ZMod Q) ≃* MulChar F E)
    (u : (ZMod Q)ˣ) (chi : MulChar F E)
    (he : e (Multiplicative.ofAdd ((Q/N : ℕ) : ZMod Q)) = chi)
    (hu : e (Multiplicative.ofAdd ((u : ZMod Q)*((Q/N : ℕ) : ZMod Q))) =
      (e (Multiplicative.ofAdd ((Q/N : ℕ) : ZMod Q)))⁻¹)
    (psi : AddChar F E) (hpsi : psi ≠ 1) (x : F) :
    gprvSymmetricSum Q e u ((m*(Q/N) : ℕ) : ZMod Q) psi x =
      mccarthySymmetricSum Q (chi^m) psi x := by
  have ht := inverse_residue_alignment_top Q e u ((Q/N : ℕ) : ZMod Q) m hu
  rw [← Nat.cast_mul] at ht
  obtain ⟨h1,h2⟩ := aligned_character_top_pair Q N m e chi he
  unfold gprvSymmetricSum mccarthySymmetricSum
  rw [actual_trivial_lower_gauss_square psi hpsi, div_one]
  rw [inverse_character_generator_comparison Q e u _ ht psi x, h1,h2]

/-- The literature trace theorem is an equality on the GPRV
specialization, not a hypothesis asserting the McCarthy conclusion. -/
theorem specialized_trace_comparison (Q N m : ℕ) [NeZero Q]
    [Fintype (MulChar F E)]
    (e : Multiplicative (ZMod Q) ≃* MulChar F E)
    (u : (ZMod Q)ˣ) (chi : MulChar F E)
    (he : e (Multiplicative.ofAdd ((Q/N : ℕ) : ZMod Q)) = chi)
    (hu : e (Multiplicative.ofAdd ((u : ZMod Q)*((Q/N : ℕ) : ZMod Q))) =
      (e (Multiplicative.ofAdd ((Q/N : ℕ) : ZMod Q)))⁻¹)
    (psi : AddChar F E) (hpsi : psi ≠ 1) (trace : E)
    (t : F)
    (hGPRV : trace = gprvSymmetricSum Q e u
      ((m*(Q/N) : ℕ) : ZMod Q) psi t) :
    mccarthySymmetricSum Q (chi^m) psi t = trace := by
  rw [hGPRV, specialized_gprv_eq_mccarthy Q N m e u chi he hu psi hpsi t]
end
end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.specialized_gprv_eq_mccarthy
#print axioms PaperIIClean.Manuscript.Normalization.specialized_trace_comparison
