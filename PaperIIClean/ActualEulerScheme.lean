import PaperIIClean.GPRVEulerGeometry
import PaperIIClean.GPRVGeometricIrreducibility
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

abbrev equationRing := AdjoinRoot (eulerCoverEquation F N xi)

/-- The affine equation generates the kernel of the coordinate projection. -/
theorem equationMap_ker :
    RingHom.ker (AdjoinRoot.mk (eulerCoverEquation F N xi)) = equationIdeal F N xi := by
  ext g
  change AdjoinRoot.mk (eulerCoverEquation F N xi) g = 0 ↔
    g ∈ Ideal.span {eulerCoverEquation F N xi}
  rw [AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton]

def denominatorClass : equationRing F N xi :=
  AdjoinRoot.of (eulerCoverEquation F N xi) (eulerCoverDenominator F)

abbrev affineEulerRing := Localization.Away (denominatorClass F N xi)

def affineEulerScheme : Scheme := Spec (CommRingCat.of (affineEulerRing F N xi))

def affineEulerBaseMap : F →+* affineEulerRing F N xi :=
  ((algebraMap (equationRing F N xi) (affineEulerRing F N xi)).comp
    (AdjoinRoot.of (eulerCoverEquation F N xi))).comp Polynomial.C

def affineEulerStructure : affineEulerScheme F N xi ⟶ Spec (CommRingCat.of F) :=
  Spec.map (CommRingCat.ofHom (affineEulerBaseMap F N xi))

/-- The same equation on actual field-valued affine coordinates. -/
theorem affine_equation_iff (x U : F) (hx : x ≠ 1) :
    (1-x)*U^N - x*(1-xi*x) = 0 ↔ U^N = Module7.eulerR xi x := by
  have hd : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [Module7.eulerR, eq_div_iff hd, sub_eq_zero, mul_comm (1-x)]

end
end PaperIIClean.Manuscript.EulerScheme
#print axioms PaperIIClean.Manuscript.EulerScheme.equationMap_ker
#print axioms PaperIIClean.Manuscript.EulerScheme.affineEulerScheme
#print axioms PaperIIClean.Manuscript.EulerScheme.affineEulerStructure
#print axioms PaperIIClean.Manuscript.EulerScheme.affine_equation_iff


/-! Actual field-valued points of the localized affine chart, and the
generic Kummer algebra over F(x). The latter is a field for the
manuscript's odd prime powers, by the already proved irreducibility.
These are steps towards the normalization and deck action in #14;
no identification with the function field of a proper model is assumed. -/
namespace PaperIIClean.Manuscript.EulerScheme
open Polynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable (F : Type*) [Field F] (N : ℕ) (xi : F)

def equationPointMap (x U : F)
    (h : (1-x)*U^N - x*(1-xi*x) = 0) :
    equationRing F N xi →+* F :=
  AdjoinRoot.lift (Polynomial.evalRingHom x) U (by
    simpa [eulerCoverEquation, eulerCoverDenominator, eulerCoverNumerator] using h)

theorem equation_point_denominator (x U : F)
    (h : (1-x)*U^N - x*(1-xi*x) = 0) :
    equationPointMap F N xi x U h (denominatorClass F N xi) = 1-x := by
  simp [equationPointMap, denominatorClass, eulerCoverDenominator]

def affinePointMap (x U : F) (hx : x ≠ 1)
    (h : (1-x)*U^N - x*(1-xi*x) = 0) : affineEulerRing F N xi →+* F :=
  IsLocalization.Away.lift (denominatorClass F N xi)
    (g := equationPointMap F N xi x U h) (by
      rw [equation_point_denominator]
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx.symm))

theorem affine_point_root (x U : F) (hx : x ≠ 1)
    (h : (1-x)*U^N - x*(1-xi*x) = 0) :
    affinePointMap F N xi x U hx h
      (algebraMap (equationRing F N xi) (affineEulerRing F N xi)
        (AdjoinRoot.root (eulerCoverEquation F N xi))) = U := by
  rw [affinePointMap, IsLocalization.Away.lift_eq]
  simp [equationPointMap]

theorem affine_point_base (x U c : F) (hx : x ≠ 1)
    (h : (1-x)*U^N - x*(1-xi*x) = 0) :
    affinePointMap F N xi x U hx h (affineEulerBaseMap F N xi c) = c := by
  change affinePointMap F N xi x U hx h
    (algebraMap (equationRing F N xi) (affineEulerRing F N xi)
      (AdjoinRoot.of (eulerCoverEquation F N xi) (Polynomial.C c))) = c
  rw [affinePointMap, IsLocalization.Away.lift_eq]
  simp [equationPointMap]

def genericEulerRadicand : RatFunc F :=
  RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) / (1 - RatFunc.X)

def genericEulerPolynomial : Polynomial (RatFunc F) :=
  X^N - C (genericEulerRadicand F xi)

abbrev genericEulerAlgebra := AdjoinRoot (genericEulerPolynomial F N xi)

theorem generic_euler_isField (p a : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (ha : a ≠ 0) : IsField (genericEulerAlgebra F (p^a) xi) := by
  apply (AdjoinRoot.isField_iff_irreducible).2
  exact PaperIIClean.Step10.eulerKummer_irreducible F xi p a hp hp2 ha

theorem generic_euler_root_power :
    (AdjoinRoot.root (genericEulerPolynomial F N xi))^N =
      AdjoinRoot.of (genericEulerPolynomial F N xi) (genericEulerRadicand F xi) := by
  have h := AdjoinRoot.mk_self (genericEulerPolynomial F N xi)
  change AdjoinRoot.mk (genericEulerPolynomial F N xi)
    (X^N - C (genericEulerRadicand F xi)) = 0 at h
  rw [map_sub, map_pow, AdjoinRoot.mk_X] at h
  exact sub_eq_zero.mp h

/-- The deck map on the actual generic Euler algebra, fixing the
rational function field and multiplying its chosen Kummer root. -/
def genericDeck (z : RatFunc F) (hz : z^N = 1) :
    genericEulerAlgebra F N xi →+* genericEulerAlgebra F N xi :=
  AdjoinRoot.lift (AdjoinRoot.of (genericEulerPolynomial F N xi))
    (AdjoinRoot.of (genericEulerPolynomial F N xi) z *
      AdjoinRoot.root (genericEulerPolynomial F N xi)) (by
        change (Polynomial.eval₂RingHom
          (AdjoinRoot.of (genericEulerPolynomial F N xi))
          (AdjoinRoot.of (genericEulerPolynomial F N xi) z *
            AdjoinRoot.root (genericEulerPolynomial F N xi)))
          (X^N - C (genericEulerRadicand F xi)) = 0
        rw [map_sub, map_pow]
        change (AdjoinRoot.of (genericEulerPolynomial F N xi) z *
          AdjoinRoot.root (genericEulerPolynomial F N xi))^N -
          AdjoinRoot.of (genericEulerPolynomial F N xi) (genericEulerRadicand F xi) = 0
        rw [mul_pow, ← map_pow, hz, map_one, one_mul]
        exact sub_eq_zero.mpr (generic_euler_root_power F N xi))

theorem generic_deck_root (z : RatFunc F) (hz : z^N = 1) :
    genericDeck F N xi z hz (AdjoinRoot.root (genericEulerPolynomial F N xi)) =
      AdjoinRoot.of (genericEulerPolynomial F N xi) z *
        AdjoinRoot.root (genericEulerPolynomial F N xi) := by
  simp [genericDeck]

theorem generic_deck_base (z : RatFunc F) (hz : z^N = 1) (b : RatFunc F) :
    genericDeck F N xi z hz (AdjoinRoot.of (genericEulerPolynomial F N xi) b) =
      AdjoinRoot.of (genericEulerPolynomial F N xi) b := by
  simp [genericDeck]

theorem generic_deck_inverse (z w : RatFunc F) (hz : z^N = 1)
    (hw : w^N = 1) (hzw : z*w = 1) :
    (genericDeck F N xi z hz).comp (genericDeck F N xi w hw) =
      RingHom.id (genericEulerAlgebra F N xi) := by
  apply AdjoinRoot.ringHom_ext
  · ext b
    simp only [RingHom.comp_apply, generic_deck_base, RingHom.id_apply]
  · simp only [RingHom.comp_apply, generic_deck_root, map_mul, generic_deck_base,
      RingHom.id_apply]
    rw [← mul_assoc, ← map_mul, mul_comm w z, hzw, map_one, one_mul]

end
end PaperIIClean.Manuscript.EulerScheme
#print axioms PaperIIClean.Manuscript.EulerScheme.affinePointMap
#print axioms PaperIIClean.Manuscript.EulerScheme.affine_point_root
#print axioms PaperIIClean.Manuscript.EulerScheme.affine_point_base
#print axioms PaperIIClean.Manuscript.EulerScheme.generic_euler_isField
#print axioms PaperIIClean.Manuscript.EulerScheme.generic_euler_root_power
#print axioms PaperIIClean.Manuscript.EulerScheme.genericDeck
#print axioms PaperIIClean.Manuscript.EulerScheme.generic_deck_inverse


/-! Paper I reuse: the generic-cover degree and the deck equivalence
follow the mathematical approach of AxiomProver's
HilbertModularity/Hypergeometric/EulerCover/FunctionField.lean and
RingTheory/AdjoinRoot/RootsOfUnity.lean. This independently formulated
bridge uses only the pinned Mathlib and Paper II declarations. -/
namespace PaperIIClean.Manuscript.EulerScheme
open Polynomial
noncomputable section
variable (F : Type*) [Field F] (N : ℕ) (xi : F)

theorem generic_euler_monic (hN : N ≠ 0) :
    (genericEulerPolynomial F N xi).Monic :=
  Polynomial.monic_X_pow_sub_C _ hN

theorem generic_euler_degree :
    (genericEulerPolynomial F N xi).natDegree = N :=
  Polynomial.natDegree_X_pow_sub_C

theorem generic_euler_finite (hN : N ≠ 0) :
    Module.Finite (RatFunc F) (genericEulerAlgebra F N xi) :=
  (generic_euler_monic F N xi hN).finite_adjoinRoot

/-- Degree of the generic fibre over the actual rational-function field. -/
theorem generic_euler_finrank (hN : N ≠ 0) :
    Module.finrank (RatFunc F) (genericEulerAlgebra F N xi) = N := by
  rw [(AdjoinRoot.powerBasis' (generic_euler_monic F N xi hN)).finrank]
  exact generic_euler_degree F N xi

/-- The generic algebra remains a field over algebraically closed constants.
This does not assert integrality of the whole affine or proper scheme. -/
theorem generic_euler_geometric_field (p a : ℕ) (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (ha : a ≠ 0) :
    IsField (genericEulerAlgebra (AlgebraicClosure F) (p^a)
      (algebraMap F (AlgebraicClosure F) xi)) :=
  generic_euler_isField (AlgebraicClosure F)
    (algebraMap F (AlgebraicClosure F) xi) p a hp hp2 ha

/-- Upgrade the already constructed deck endomorphism to an equivalence. -/
def genericDeckEquiv (hN : N ≠ 0) (z : RatFunc F) (hz : z^N = 1) :
    genericEulerAlgebra F N xi ≃+* genericEulerAlgebra F N xi := by
  have hz' : z ≠ 0 := by
    intro h
    simp [h, hN] at hz
  exact RingEquiv.ofRingHom (genericDeck F N xi z hz)
    (genericDeck F N xi z⁻¹ (by rw [inv_pow, hz, inv_one]))
    (generic_deck_inverse F N xi z z⁻¹ hz
      (by rw [inv_pow, hz, inv_one]) (mul_inv_cancel₀ hz'))
    (generic_deck_inverse F N xi z⁻¹ z
      (by rw [inv_pow, hz, inv_one]) hz (inv_mul_cancel₀ hz'))

end
end PaperIIClean.Manuscript.EulerScheme
#print axioms PaperIIClean.Manuscript.EulerScheme.generic_euler_finrank
#print axioms PaperIIClean.Manuscript.EulerScheme.generic_euler_geometric_field
#print axioms PaperIIClean.Manuscript.EulerScheme.genericDeckEquiv
