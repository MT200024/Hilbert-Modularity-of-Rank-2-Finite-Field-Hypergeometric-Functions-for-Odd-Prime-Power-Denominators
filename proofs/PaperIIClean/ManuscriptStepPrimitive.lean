import PaperIIClean.PrimitiveCRTIntegration

/-! #16. The two complementary projectors on the linear realization.
Geometric realization as abelian subvarieties is a separate obligation. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open Polynomial
variable {F X : Type*} [Field F] [AddCommGroup X] [Module F X]

theorem primitive_orthogonal_projectors (T : Module.End F X) (P Q A B : Polynomial F)
    (hbez : A * P + B * Q = 1) (hann : Polynomial.aeval T (P * Q) = 0) :
    let U := Polynomial.aeval T (B * Q)
    let V := Polynomial.aeval T (A * P)
    U.range = (Polynomial.aeval T P).ker ∧ V.range = (Polynomial.aeval T Q).ker ∧
    V + U = 1 ∧ U * V = 0 ∧ V * U = 0 ∧ U * U = U ∧ V * V = V := by
  intro U V
  have hs : V + U = 1 := by
    unfold V U
    rw [← map_add, hbez, map_one]
  have hz : U * V = 0 := by
    unfold U V
    rw [← map_mul, show B * Q * (A * P) = B * A * (P * Q) by ring, map_mul, hann, mul_zero]
  have hv : V * U = 0 := by
    unfold V U
    rw [← map_mul, show A * P * (B * Q) = A * B * (P * Q) by ring, map_mul, hann, mul_zero]
  refine ⟨crt_projector_range T P Q A B hbez hann, crt_old_projector_range T P Q A B hbez hann,
    hs, hz, hv, ?_, ?_⟩
  · calc
      U * U = U * (V + U) := by rw [mul_add, hz, zero_add]
      _ = U := by rw [hs, mul_one]
  · calc
      V * V = V * (V + U) := by rw [mul_add, hv, add_zero]
      _ = V := by rw [hs, mul_one]

end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
