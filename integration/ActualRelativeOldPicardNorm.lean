import ActualOldPicardNorm
import RelativePicardNormBaseChange

/-! Actual arbitrary base changes of the old-denominator morphism.
No assumed rank or finite hypothesis is introduced. This is the ambient
Picard-group construction; the degree-zero restriction must be proved. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open PaperIIClean.Manuscript.ToricGeometry
open Stacks.SheafOfModules
open PaperIIExternal.RelativeNorm
namespace PaperIIExternal.ActualRank
noncomputable section
universe u

variable (L : Type u) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
variable (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
variable (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)
local notation "A" => affineCoordinateRing L n xi
local notation "B" => affineCoordinateRing L (n*(2*k+1)) xi
local notation "Xn" => gluedQuotientCurve L (n*(2*k+1)) g xi hd
local notation "Yn" => gluedQuotientCurve L n h xi he
local notation "sX" => gluedCurveStructure L (n*(2*k+1)) g xi hd
local notation "sY" => gluedCurveStructure L n h xi he
local notation "i0" => curveAffineChartInclusion L (n*(2*k+1)) g xi hd
local notation "j0" => curveAffineChartInclusion L n h xi he
local notation "q" => actualOldDenominatorMorphism L n k g h xi hd he hs
local notation "a" => oldAffineCurveMap L n k xi

include hs


local notation "hq" => actual_old_denominator_over_base L n k g h xi hd he hs

set_option maxHeartbeats 4000000 in
def actualOldBaseChangeMap {T : Scheme.{u}} (t : T ⟶ Spec (.of L)) :
    pullback sX t ⟶ pullback sY t :=
  curveBaseChangeMap sX sY q hq t

include ht

set_option maxHeartbeats 4000000 in
theorem actual_old_baseChange_rank {T : Scheme.{u}} (t : T ⟶ Spec (.of L)) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (actualOldBaseChangeMap L n k g h xi hd he hs t) (2*k+1) := by
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact curve_baseChange_rank sX sY q hq t (2*k+1)

set_option maxHeartbeats 4000000 in
def actualOldBaseChangePicardNorm {T : Scheme.{u}} (t : T ⟶ Spec (.of L)) :
    (pullback sX t).picardGroup →+ (pullback sY t).picardGroup := by
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact curveBaseChangePicardNorm sX sY q hq t (2*k+1) (by omega)

set_option maxHeartbeats 4000000 in
theorem actual_old_baseChange_norm_natural {T : Scheme.{u}} (t : T ⟶ Spec (.of L))
    (c : Scheme.picardGroup Xn) :
    pullbackPicardHom (pullback.fst sY t)
      (actual_old_picard_norm L n k g h xi hd he hs ht c) =
    actualOldBaseChangePicardNorm L n k g h xi hd he hs ht t
      (pullbackPicardHom (pullback.fst sX t) c) := by
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact curve_baseChange_norm_natural sX sY q hq t (2*k+1) (by omega) c

set_option maxHeartbeats 4000000 in
theorem actual_old_baseChange_norm_pullback {T : Scheme.{u}} (t : T ⟶ Spec (.of L))
    (c : (pullback sY t).picardGroup) :
    actualOldBaseChangePicardNorm L n k g h xi hd he hs ht t
      (pullbackPicardHom (actualOldBaseChangeMap L n k g h xi hd he hs t) c) =
        ((2*k+1 : ℕ) : ℤ) • c := by
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact curve_baseChange_norm_pullback sX sY q hq t (2*k+1) (by omega) c

end
end PaperIIExternal.ActualRank
#print axioms PaperIIExternal.ActualRank.actualOldBaseChangeMap
#print axioms PaperIIExternal.ActualRank.actual_old_baseChange_rank
#print axioms PaperIIExternal.ActualRank.actualOldBaseChangePicardNorm
#print axioms PaperIIExternal.ActualRank.actual_old_baseChange_norm_natural
#print axioms PaperIIExternal.ActualRank.actual_old_baseChange_norm_pullback
