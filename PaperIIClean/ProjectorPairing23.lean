import PaperIIClean.ResidualDescentAndPairing

/-! The polynomial idempotent's self-adjointness and nondegeneracy on
the same primitive image, then transport to a chosen two-dimensional
labelled realization. The canonical geometric polarization remains open. -/
namespace PaperIIClean.Manuscript.BDet
open Polynomial
noncomputable section
variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

theorem selfadjoint_polynomial_eval
    (B : V →ₗ[E] V →ₗ[E] E) (T : Module.End E V)
    (hT : ∀ x y, B (T x) y = B x (T y)) (P : Polynomial E) (x y : V) :
    B (Polynomial.aeval T P x) y = B x (Polynomial.aeval T P y) := by
  change B (P.eval₂ (algebraMap E (Module.End E V)) T x) y =
    B x (P.eval₂ (algebraMap E (Module.End E V)) T y)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.eval₂_add, LinearMap.add_apply, LinearMap.add_apply]
    simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial]
    simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul]
    rw [selfadjoint_endomorphism_pow B T hT n x y]

theorem primitive_polynomial_pairing_nondegenerate
    (B : V →ₗ[E] V →ₗ[E] E)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (T : Module.End E V) (hT : ∀ x y, B (T x) y = B x (T y))
    (P : Polynomial E)
    (he : Polynomial.aeval T P * Polynomial.aeval T P = Polynomial.aeval T P)
    (x : V) (hx : x ∈ (Polynomial.aeval T P).range)
    (hz : ∀ y ∈ (Polynomial.aeval T P).range, B x y = 0) : x = 0 :=
  primitive_projector_pairing_nondegenerate B hnd _ he
    (selfadjoint_polynomial_eval B T hT P) x hx hz

end
end PaperIIClean.Manuscript.BDet
#print axioms PaperIIClean.Manuscript.BDet.selfadjoint_polynomial_eval
#print axioms PaperIIClean.Manuscript.BDet.primitive_polynomial_pairing_nondegenerate
