import PaperIIClean.GPRVDatumArithmetic
import Mathlib

/-! #5: normalization for the genuine Gauss sum and the given order-N
character, not arbitrary exponent-indexed functions. The comparison
with GPRV's geometric theorem remains an explicit external input. -/
namespace PaperIIClean.Manuscript.Normalization
open scoped BigOperators
noncomputable section
variable {F E : Type*} [Field F] [Fintype F] [Field E]

theorem aligned_character_top_pair (Q N m : ℕ) [NeZero Q]
    (e : Multiplicative (ZMod Q) ≃* MulChar F E)
    (chi : MulChar F E)
    (he : e (Multiplicative.ofAdd ((Q/N : ℕ) : ZMod Q)) = chi) :
    e (Multiplicative.ofAdd ((m*(Q/N) : ℕ) : ZMod Q)) = chi^m ∧
      e (Multiplicative.ofAdd (-((m*(Q/N) : ℕ) : ZMod Q))) = (chi^m)⁻¹ := by
  have h : Multiplicative.ofAdd ((m*(Q/N) : ℕ) : ZMod Q) =
      (Multiplicative.ofAdd ((Q/N : ℕ) : ZMod Q))^m := by
    change ((m*(Q/N) : ℕ) : ZMod Q) = m • ((Q/N : ℕ) : ZMod Q)
    rw [nsmul_eq_mul, Nat.cast_mul]
  have htop : e (Multiplicative.ofAdd ((m*(Q/N) : ℕ) : ZMod Q)) = chi^m := by
    rw [h, map_pow, he]
  refine ⟨htop, ?_⟩
  change e ((Multiplicative.ofAdd ((m*(Q/N) : ℕ) : ZMod Q))⁻¹) = _
  rw [map_inv, htop]

theorem aligned_actual_gauss_sum (Q N m : ℕ) [NeZero Q]
    [Fintype (MulChar F E)]
    (e : Multiplicative (ZMod Q) ≃* MulChar F E)
    (chi : MulChar F E)
    (he : e (Multiplicative.ofAdd ((Q/N : ℕ) : ZMod Q)) = chi)
    (psi : AddChar F E) (x : F) :
    gaussSum Q (fun j => _root_.gaussSum (e (Multiplicative.ofAdd j)) psi)
      (fun j => (e (Multiplicative.ofAdd j)) x)
      ((m*(Q/N) : ℕ) : ZMod Q) (-((m*(Q/N) : ℕ) : ZMod Q)) =
    -(1/(Q : E)) * ∑ A : MulChar F E,
      (_root_.gaussSum (A * chi^m) psi *
        _root_.gaussSum (A * (chi^m)⁻¹) psi *
        (_root_.gaussSum A⁻¹ psi)^2) /
      (_root_.gaussSum (chi^m) psi *
        _root_.gaussSum ((chi^m)⁻¹) psi) * A x := by
  rw [actual_character_sum_reindex]
  obtain ⟨h1,h2⟩ := aligned_character_top_pair Q N m e chi he
  rw [h1,h2]

end
end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.aligned_character_top_pair
#print axioms PaperIIClean.Manuscript.Normalization.aligned_actual_gauss_sum
