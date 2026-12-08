import PaperIIClean.ActualEulerScheme

/-! Construct the deck endomorphism on the actual affine Euler chart,
not merely on its generic field or on field-valued coordinate pairs.
The extension to the smooth proper normalization and its cohomology
are subsequent geometric correspondence obligations. -/
namespace PaperIIClean.Manuscript.EulerScheme
open Polynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable (F : Type*) [Field F] (N : ℕ) (xi : F)
local notation "P" => eulerCoverEquation F N xi
local notation "A" => equationRing F N xi
local notation "B" => affineEulerRing F N xi

theorem equation_root_relation :
    AdjoinRoot.of P (eulerCoverDenominator F) * (AdjoinRoot.root P)^N =
      AdjoinRoot.of P (eulerCoverNumerator F xi) := by
  have h : AdjoinRoot.mk P P = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk P
    (C (eulerCoverDenominator F) * X^N - C (eulerCoverNumerator F xi)) = 0 at h
  rw [map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

def equationDeck (z : F) (hz : z^N = 1) : A →+* A :=
  AdjoinRoot.lift (AdjoinRoot.of P)
    (AdjoinRoot.of P (C z) * AdjoinRoot.root P) (by
      change (C (eulerCoverDenominator F) * X^N -
        C (eulerCoverNumerator F xi)).eval₂ (AdjoinRoot.of P)
          (AdjoinRoot.of P (C z) * AdjoinRoot.root P) = 0
      rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, mul_pow,
        ← map_pow, ← map_pow, hz, map_one, map_one, one_mul, eval₂_C]
      exact sub_eq_zero.mpr (equation_root_relation F N xi))

theorem equation_deck_coeff (z : F) (hz : z^N = 1) (b : F[X]) :
    equationDeck F N xi z hz (AdjoinRoot.of P b) = AdjoinRoot.of P b := by
  simp [equationDeck]

theorem equation_deck_root (z : F) (hz : z^N = 1) :
    equationDeck F N xi z hz (AdjoinRoot.root P) =
      AdjoinRoot.of P (C z) * AdjoinRoot.root P := by
  simp [equationDeck]

theorem equation_deck_denominator (z : F) (hz : z^N = 1) :
    equationDeck F N xi z hz (denominatorClass F N xi) =
      denominatorClass F N xi :=
  equation_deck_coeff F N xi z hz _

theorem equation_deck_comp_inverse (z w : F) (hz : z^N = 1)
    (hw : w^N = 1) (hzw : z*w = 1) :
    (equationDeck F N xi z hz).comp (equationDeck F N xi w hw) =
      RingHom.id A := by
  apply AdjoinRoot.ringHom_ext
  · ext b
    simp only [RingHom.comp_apply, equation_deck_coeff, RingHom.id_apply]
  · simp only [RingHom.comp_apply, equation_deck_root, map_mul,
      equation_deck_coeff, RingHom.id_apply]
    rw [← mul_assoc, ← map_mul, ← Polynomial.C_mul, mul_comm w z,
      hzw, Polynomial.C_1, map_one, one_mul]

def affineDeckRingMap (z : F) (hz : z^N = 1) : B →+* B :=
  IsLocalization.Away.lift (denominatorClass F N xi)
    (g := (algebraMap A B).comp (equationDeck F N xi z hz)) (by
      rw [RingHom.comp_apply, equation_deck_denominator]
      exact IsLocalization.Away.algebraMap_isUnit (denominatorClass F N xi))

theorem affine_deck_on_equation (z : F) (hz : z^N = 1) (b : A) :
    affineDeckRingMap F N xi z hz (algebraMap A B b) =
      algebraMap A B (equationDeck F N xi z hz b) := by
  rw [affineDeckRingMap, IsLocalization.Away.lift_eq]
  rfl

theorem affine_deck_base (z : F) (hz : z^N = 1) (c : F) :
    affineDeckRingMap F N xi z hz (affineEulerBaseMap F N xi c) =
      affineEulerBaseMap F N xi c := by
  change affineDeckRingMap F N xi z hz
    (algebraMap A B (AdjoinRoot.of P (C c))) = _
  rw [affine_deck_on_equation, equation_deck_coeff]
  rfl

def affineDeckScheme (z : F) (hz : z^N = 1) :
    affineEulerScheme F N xi ⟶ affineEulerScheme F N xi :=
  Spec.map (CommRingCat.ofHom (affineDeckRingMap F N xi z hz))

theorem affine_deck_over_base (z : F) (hz : z^N = 1) :
    affineDeckScheme F N xi z hz ≫ affineEulerStructure F N xi =
      affineEulerStructure F N xi := by
  have h : (affineDeckRingMap F N xi z hz).comp (affineEulerBaseMap F N xi) =
      affineEulerBaseMap F N xi := by
    ext c
    exact affine_deck_base F N xi z hz c
  unfold affineDeckScheme affineEulerStructure
  rw [← Spec.map_comp]
  congr 1
  ext c
  exact DFunLike.congr_fun h c

end
end PaperIIClean.Manuscript.EulerScheme
#print axioms PaperIIClean.Manuscript.EulerScheme.equation_root_relation
#print axioms PaperIIClean.Manuscript.EulerScheme.equationDeck
#print axioms PaperIIClean.Manuscript.EulerScheme.equation_deck_coeff
#print axioms PaperIIClean.Manuscript.EulerScheme.equation_deck_root
#print axioms PaperIIClean.Manuscript.EulerScheme.equation_deck_denominator
#print axioms PaperIIClean.Manuscript.EulerScheme.equation_deck_comp_inverse
#print axioms PaperIIClean.Manuscript.EulerScheme.affineDeckRingMap
#print axioms PaperIIClean.Manuscript.EulerScheme.affine_deck_on_equation
#print axioms PaperIIClean.Manuscript.EulerScheme.affine_deck_base
#print axioms PaperIIClean.Manuscript.EulerScheme.affineDeckScheme
#print axioms PaperIIClean.Manuscript.EulerScheme.affine_deck_over_base
