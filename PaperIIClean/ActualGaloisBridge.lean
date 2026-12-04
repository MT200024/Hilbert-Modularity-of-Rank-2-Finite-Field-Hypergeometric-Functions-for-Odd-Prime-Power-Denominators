import Mathlib

/-!
Adapted from the continuous Galois representation API of FLT,
FLT/Deformations/RepresentationTheory/GaloisRep.lean, revision
9b206551518fab091d7c5170fece4e0f414646cc.
Copyright (c) 2025 Kevin Buzzard; authors Kevin Buzzard, Ruben Van de
Velde, Pietro Monticone; Apache-2.0. This is a small compatibility
implementation using the pinned Mathlib absolute Galois group,
not a claim that the entire FLT library is imported.
-/
namespace PaperIIClean.Manuscript.ActualGalois
noncomputable section
variable (K E V : Type*) [Field K] [Field E] [TopologicalSpace E]
  [AddCommGroup V] [Module E V]

/-- Continuous linear action of the actual absolute Galois group
with the module topology on the endomorphism algebra. -/
def ContinuousGaloisRep :=
  letI := moduleTopology E (Module.End E V)
  Field.absoluteGaloisGroup K →ₜ* Module.End E V

variable {K E V}

def toRepresentation (rho : ContinuousGaloisRep K E V) :
    Representation E (Field.absoluteGaloisGroup K) V :=
  letI := moduleTopology E (Module.End E V)
  rho.toMonoidHom

variable {L : Type*} [Field L]

/-- Restriction through the actual Mathlib map of absolute Galois groups.
The choice of algebraic closure embedding is the one in Mathlib. -/
def restrict (rho : ContinuousGaloisRep K E V) (f : K →+* L) :
    ContinuousGaloisRep L E V :=
  letI := moduleTopology E (Module.End E V)
  rho.comp (Field.absoluteGaloisGroup.map f)

theorem restrict_apply (rho : ContinuousGaloisRep K E V) (f : K →+* L)
    (g : Field.absoluteGaloisGroup L) :
    toRepresentation (restrict rho f) g =
      toRepresentation rho (Field.absoluteGaloisGroup.map f g) := rfl

theorem inverse_frobenius_action (rho : ContinuousGaloisRep K E V)
    (arith : Field.absoluteGaloisGroup K) :
    toRepresentation rho arith * toRepresentation rho arith⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

end
end PaperIIClean.Manuscript.ActualGalois
#print axioms PaperIIClean.Manuscript.ActualGalois.ContinuousGaloisRep
#print axioms PaperIIClean.Manuscript.ActualGalois.toRepresentation
#print axioms PaperIIClean.Manuscript.ActualGalois.restrict
#print axioms PaperIIClean.Manuscript.ActualGalois.restrict_apply
#print axioms PaperIIClean.Manuscript.ActualGalois.inverse_frobenius_action
