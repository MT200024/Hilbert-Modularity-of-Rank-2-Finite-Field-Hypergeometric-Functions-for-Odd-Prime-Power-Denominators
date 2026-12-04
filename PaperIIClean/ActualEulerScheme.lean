import PaperIIClean.GPRVEulerGeometry
import PaperIIClean.EulerResidualTrace
import Mathlib

/-! #14 and #20: construct the actual affine Euler scheme away from
the pole x=1. The normal proper model and its etale cohomology will
be compared through the open immersion, not through a surrogate
vector space. No existence of a compactification is assumed here. -/
namespace PaperIIClean.Manuscript.EulerScheme
open AlgebraicGeometry CategoryTheory
noncomputable section
variable (F : Type*) [Field F] (N : ℕ) (xi : F)

def equationIdeal : Ideal (Polynomial (Polynomial F)) :=
  Ideal.span {eulerCoverEquation F N xi}

abbrev equationRing := Polynomial (Polynomial F) ⧸ equationIdeal F N xi

def denominatorClass : equationRing F N xi :=
  Ideal.Quotient.mk _ (Polynomial.C (eulerCoverDenominator F))

abbrev affineEulerRing := Localization.Away (denominatorClass F N xi)

def affineEulerScheme : Scheme := Spec (CommRingCat.of (affineEulerRing F N xi))

def affineEulerBaseMap : F →+* affineEulerRing F N xi :=
  (algebraMap (equationRing F N xi) (affineEulerRing F N xi)).comp
    ((Ideal.Quotient.mk (equationIdeal F N xi)).comp
      (Polynomial.C.comp Polynomial.C))

def affineEulerStructure : affineEulerScheme F N xi ⟶ Spec (CommRingCat.of F) :=
  Spec.map (CommRingCat.ofHom (affineEulerBaseMap F N xi))

/-- The same equation on actual field-valued affine coordinates. -/
theorem affine_equation_iff (x U : F) (hx : x ≠ 1) :
    (1-x)*U^N - x*(1-xi*x) = 0 ↔ U^N = Module7.eulerR xi x := by
  have hd : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [Module7.eulerR, eq_div_iff hd, sub_eq_zero, mul_comm (1-x)]

end
end PaperIIClean.Manuscript.EulerScheme
#print axioms PaperIIClean.Manuscript.EulerScheme.affineEulerScheme
#print axioms PaperIIClean.Manuscript.EulerScheme.affineEulerStructure
#print axioms PaperIIClean.Manuscript.EulerScheme.affine_equation_iff
