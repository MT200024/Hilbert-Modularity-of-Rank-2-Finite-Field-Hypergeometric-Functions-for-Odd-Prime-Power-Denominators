import PaperIIClean.PrescribedResidue5
import PaperIIClean.ActualCharacterNormalization
import PaperIIClean.EulerResidualTrace
import PaperIIClean.Focus5Normalization

/-! #5 and #24: arithmetic of finite-field normalization and the
residual Euler sum. No geometric Frobenius comparison is asserted. -/
namespace PaperIIClean.NonGeometric.A
theorem residue_count_congruence (p q k : ℕ)
    (hq : q = p*k+1) : (q : ZMod p) = 1 := by
  rw [hq]
  push_cast
  simp
theorem reduced_euler_from_card {k : Type*} [CommRing k] (q : k)
    (hq : q = 1) : -(q - 3) = 2 := by rw [hq]; ring
end PaperIIClean.NonGeometric.A
