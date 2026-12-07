import PaperIIClean.ActualEulerScheme

/-! Actual affine denominator-change morphism. This is a new construction
on the same cleared Euler equation and its pole localization, not an
assumed map on a Jacobian. Inspired by the general-N exponent-change
method audited in Paper I; no Paper I source is imported.
Proper extension, quotient compatibility and cohomological rank remain. -/
namespace PaperIIClean.Manuscript.EulerScheme
open Polynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable (F : Type*) [Field F] (xi : F)

abbrev eqRoot (n : ℕ) := AdjoinRoot.root (eulerCoverEquation F n xi)
abbrev eqBase (n : ℕ) := AdjoinRoot.of (eulerCoverEquation F n xi)

theorem cleared_root_relation (n : ℕ) :
    eqBase F xi n (eulerCoverDenominator F) * (eqRoot F xi n)^n =
      eqBase F xi n (eulerCoverNumerator F xi) := by
  have h : AdjoinRoot.mk (eulerCoverEquation F n xi) (eulerCoverEquation F n xi) = 0 :=
    AdjoinRoot.mk_self
  change AdjoinRoot.mk (eulerCoverEquation F n xi)
    (C (eulerCoverDenominator F) * X^n - C (eulerCoverNumerator F xi)) = 0 at h
  rw [map_sub, map_mul, map_pow, AdjoinRoot.mk_X] at h
  exact sub_eq_zero.mp h

/-- The lower denominator root goes to the d-th power of the upper root. -/
def equationPowerMap (m d : ℕ) :
    equationRing F m xi →+* equationRing F (m*d) xi :=
  AdjoinRoot.lift (eqBase F xi (m*d)) ((eqRoot F xi (m*d))^d) (by
    change (eulerCoverEquation F m xi).eval₂ (eqBase F xi (m*d))
      ((eqRoot F xi (m*d))^d) = 0
    have he : eulerCoverEquation F m xi =
        C (eulerCoverDenominator F) * X^m - C (eulerCoverNumerator F xi) := rfl
    rw [he, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    rw [← pow_mul, Nat.mul_comm d m, cleared_root_relation]
    exact sub_self _)

theorem equation_power_base (m d : ℕ) (b : Polynomial F) :
    equationPowerMap F xi m d (eqBase F xi m b) = eqBase F xi (m*d) b := by
  simp [equationPowerMap, eqBase]

theorem equation_power_root (m d : ℕ) :
    equationPowerMap F xi m d (eqRoot F xi m) = (eqRoot F xi (m*d))^d := by
  simp [equationPowerMap, eqRoot]

def affinePowerMap (m d : ℕ) :
    affineEulerRing F m xi →+* affineEulerRing F (m*d) xi :=
  IsLocalization.Away.lift (denominatorClass F m xi)
    (g := (algebraMap (equationRing F (m*d) xi) (affineEulerRing F (m*d) xi)).comp
      (equationPowerMap F xi m d)) (by
        change IsUnit (algebraMap (equationRing F (m*d) xi)
          (affineEulerRing F (m*d) xi)
          (equationPowerMap F xi m d (eqBase F xi m (eulerCoverDenominator F))))
        rw [equation_power_base]
        exact IsLocalization.Away.algebraMap_isUnit (denominatorClass F (m*d) xi))

/-- Actual morphism of affine Euler schemes, in the geometric direction. -/
def affinePowerMorphism (m d : ℕ) :
    affineEulerScheme F (m*d) xi ⟶ affineEulerScheme F m xi :=
  Spec.map (CommRingCat.ofHom (affinePowerMap F xi m d))

theorem affine_power_root (m d : ℕ) :
    affinePowerMap F xi m d
      (algebraMap (equationRing F m xi) (affineEulerRing F m xi) (eqRoot F xi m)) =
    (algebraMap (equationRing F (m*d) xi) (affineEulerRing F (m*d) xi)
      (eqRoot F xi (m*d)))^d := by
  rw [affinePowerMap, IsLocalization.Away.lift_eq]
  simp only [RingHom.comp_apply, equation_power_root, map_pow]

theorem affine_power_base (m d : ℕ) (b : Polynomial F) :
    affinePowerMap F xi m d
      (algebraMap (equationRing F m xi) (affineEulerRing F m xi) (eqBase F xi m b)) =
    algebraMap (equationRing F (m*d) xi) (affineEulerRing F (m*d) xi)
      (eqBase F xi (m*d) b) := by
  rw [affinePowerMap, IsLocalization.Away.lift_eq]
  simp only [RingHom.comp_apply, equation_power_base]

/-- The branch-open comparison in the normalized coordinate y=(1-x)U. -/
theorem normalized_coordinate_equation (n : ℕ) (x U : F)
    (hn : n ≠ 0) (hx : x ≠ 1) (h : U^n = Module7.eulerR xi x) :
    ((1-x)*U)^n = x * (1-x)^(n-1) * (1-xi*x) := by
  have hd : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have he : (1-x)*U^n = x*(1-xi*x) := by
    rw [h, Module7.eulerR]
    field_simp
  have hn' : n-1+1 = n := by omega
  calc
    ((1-x)*U)^n = (1-x)^n * U^n := mul_pow _ _ _
    _ = (1-x)^(n-1) * ((1-x)*U^n) := by
      rw [← mul_assoc, ← pow_succ, hn']
    _ = _ := by rw [he]; ring

/-- The normalized polynomial for the Paper I coordinate y=(1-x)U.
The two pole-localized coordinate rings are not yet proved isomorphic. -/
def normalizedEulerPolynomial (n : ℕ) : Polynomial (Polynomial F) :=
  X^n - C ((eulerCoverDenominator F)^(n-1) * eulerCoverNumerator F xi)

def affineCoefficientMap (n : ℕ) : Polynomial F →+* affineEulerRing F n xi :=
  (algebraMap (equationRing F n xi) (affineEulerRing F n xi)).comp (eqBase F xi n)

def affineNormalizedRoot (n : ℕ) : affineEulerRing F n xi :=
  affineCoefficientMap F xi n (eulerCoverDenominator F) *
    algebraMap (equationRing F n xi) (affineEulerRing F n xi) (eqRoot F xi n)

theorem affine_normalized_root_power (n : ℕ) (hn : n ≠ 0) :
    (affineNormalizedRoot F xi n)^n =
      affineCoefficientMap F xi n ((eulerCoverDenominator F)^(n-1) *
        eulerCoverNumerator F xi) := by
  let A := affineCoefficientMap F xi n
  let z := algebraMap (equationRing F n xi) (affineEulerRing F n xi) (eqRoot F xi n)
  let d := A (eulerCoverDenominator F)
  have he : d*z^n = A (eulerCoverNumerator F xi) := by
    simpa only [d,z,A,affineCoefficientMap,RingHom.comp_apply,map_mul,map_pow] using
      congrArg (algebraMap (equationRing F n xi) (affineEulerRing F n xi))
        (cleared_root_relation F xi n)
  have hn' : n-1+1 = n := by omega
  change (d*z)^n = A ((eulerCoverDenominator F)^(n-1) * eulerCoverNumerator F xi)
  calc
    (d*z)^n = d^(n-1)*(d*z^n) := by
      rw [mul_pow, ← mul_assoc, ← pow_succ, hn']
    _ = A ((eulerCoverDenominator F)^(n-1) * eulerCoverNumerator F xi) := by
      rw [he, map_mul, map_pow]
      rfl

/-- An actual homomorphism from the normalized root algebra, not just a
coordinate formula over fields. The reverse map and localization are next. -/
def normalizedToAffineRing (n : ℕ) (hn : n ≠ 0) :
    AdjoinRoot (normalizedEulerPolynomial F xi n) →+* affineEulerRing F n xi :=
  AdjoinRoot.lift (affineCoefficientMap F xi n) (affineNormalizedRoot F xi n) (by
    change (normalizedEulerPolynomial F xi n).eval₂ (affineCoefficientMap F xi n)
      (affineNormalizedRoot F xi n) = 0
    rw [show normalizedEulerPolynomial F xi n =
      X^n - C ((eulerCoverDenominator F)^(n-1) * eulerCoverNumerator F xi) from rfl,
      Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr (affine_normalized_root_power F xi n hn))

theorem normalized_to_affine_root (n : ℕ) (hn : n ≠ 0) :
    normalizedToAffineRing F xi n hn (AdjoinRoot.root (normalizedEulerPolynomial F xi n)) =
      affineNormalizedRoot F xi n := by
  simp [normalizedToAffineRing]

end
end PaperIIClean.Manuscript.EulerScheme
#print axioms PaperIIClean.Manuscript.EulerScheme.cleared_root_relation
#print axioms PaperIIClean.Manuscript.EulerScheme.equationPowerMap
#print axioms PaperIIClean.Manuscript.EulerScheme.affinePowerMorphism
#print axioms PaperIIClean.Manuscript.EulerScheme.affine_power_root
#print axioms PaperIIClean.Manuscript.EulerScheme.affine_power_base
#print axioms PaperIIClean.Manuscript.EulerScheme.normalized_coordinate_equation

#print axioms PaperIIClean.Manuscript.EulerScheme.affine_normalized_root_power
#print axioms PaperIIClean.Manuscript.EulerScheme.normalizedToAffineRing
#print axioms PaperIIClean.Manuscript.EulerScheme.normalized_to_affine_root
