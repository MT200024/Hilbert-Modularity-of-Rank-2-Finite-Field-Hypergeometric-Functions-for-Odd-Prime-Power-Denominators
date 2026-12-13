import JacobianNormYoneda
import PaperIIClean.CompletedCuspParity
import Mordell.Jacobian.Existence
import Mordell.Jacobian.Dimension
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardClosedSubscheme
import StacksFrontier.RingTheory.NoetherNormalization.Basic
import StacksFrontier.AlgebraicGeometry.Duality.Lichtenbaum.VarietyTopCohomology
import StacksFrontier.AlgebraicGeometry.Curves.FunctionFieldCategories
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.PicardOfCurve
import StacksFrontier.AlgebraicGeometry.Picard.AbelMapFibreEuler
import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackPower

/-! Actual Dickson quotient specialization of the external Jacobian construction.
The three remaining geometric class hypotheses must be established on this
particular curve; this file does not declare them as axioms or claim #15/#16.
The rational divisor is constructed from the existing branch-point section.
-/

open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry

namespace PaperIIExternal
noncomputable section
universe u

variable (L : Type u) [Field L] [CharZero L] (N g : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "sc" => gluedCurveStructure L N g xi hd
local notation "pc" => curveBranchBasePoint L N g xi hd

theorem dickson_branch_point_closed :
    IsClosed ({GenusOne.point pc} : Set Xc) := by
  letI : IsProper sc := glued_curve_absolute_proper L N g xi hd
  exact GenusOne.isClosed_point sc pc (curve_branch_base_point_section L N g xi hd)

theorem dickson_branch_point_degree :
    (sc).residueDegree (GenusOne.point pc) = 1 := by
  letI : IsProper sc := glued_curve_absolute_proper L N g xi hd
  have hp : pc ≫ sc = 𝟙 _ := curve_branch_base_point_section L N g xi hd
  letI : IsClosedImmersion pc :=
    Stacks.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section sc pc hp
  letI : IsClosedImmersion (pc ≫ sc) := by rw [hp]; infer_instance
  exact Stacks.Chow.residueDegree_eq_one_of_isClosedImmersion_comp pc sc
    (IsLocalRing.closedPoint L)

def dicksonDegreeOneDivisor :
    {x : Xc // IsClosed ({x} : Set Xc)} →₀ ℤ := by
  classical
  exact Finsupp.single ⟨GenusOne.point pc, dickson_branch_point_closed L N g xi hd⟩ 1

theorem dickson_divisor_degree :
    (dicksonDegreeOneDivisor L N g xi hd).sum
      (fun x n => n * ((sc).residueDegree x.1 : ℤ)) = 1 := by
  classical
  simp [dicksonDegreeOneDivisor, dickson_branch_point_degree]

/-- The curve and divisor are the actual ones. The class instance is a
remaining geometric obligation, not a manuscript certificate. -/
def dicksonCurveWithDegreeOneDivisor
    [Faltings.IsSmoothProjectiveCurve L sc] : Faltings.CurveWithDegreeOneDivisor L where
  C := Xc
  f := sc
  isSmoothProjectiveCurve := inferInstance
  P := dicksonDegreeOneDivisor L N g xi hd
  degree_P := dickson_divisor_degree L N g xi hd

theorem dickson_jacobian_exists
    [Faltings.IsSmoothProjectiveCurve L sc] :
    Nonempty (Faltings.Jacobian L sc) :=
  (Faltings.Jacobian.nonempty_and_existsUnique_iso L
    (dicksonCurveWithDegreeOneDivisor L N g xi hd)).1

def dicksonJacobian
    [Faltings.IsSmoothProjectiveCurve L sc] : Faltings.Jacobian L sc :=
  Classical.choice (dickson_jacobian_exists L N g xi hd)

/-- The rank-two monic affine algebra is integral over the polynomial ring
and its structure map is injective. Thus the actual affine chart has dimension one. -/
theorem dickson_affine_krull_dim :
    topologicalKrullDim (Spec (CommRingCat.of (affineCoordinateRing L N xi))) = 1 := by
  letI : Module.Finite (Polynomial L) (affineCoordinateRing L N xi) :=
    affine_double_cover_finite N xi
  letI : Algebra.IsIntegral (Polynomial L) (affineCoordinateRing L N xi) :=
    Algebra.IsIntegral.of_finite _ _
  have hpos : 0 < (branchEquation L N xi).natDegree := by
    rw [branchEquation_degree]; decide
  have hdegree : 0 < (branchEquation L N xi).degree := by
    rw [Polynomial.degree_eq_natDegree (branchEquation_monic L N xi).ne_zero]
    exact_mod_cast hpos
  have hinj : Function.Injective (algebraMap (Polynomial L) (affineCoordinateRing L N xi)) := by
    simpa only [AdjoinRoot.algebraMap_eq] using
      (AdjoinRoot.of.injective_of_monic_of_degree_pos (branchEquation_monic L N xi) hdegree)
  have hd' := ringKrullDim_eq_of_injective_isIntegral
    (algebraMap (Polynomial L) (affineCoordinateRing L N xi)) hinj
    (algebraMap_isIntegral_iff.mpr inferInstance)
  change topologicalKrullDim (PrimeSpectrum (affineCoordinateRing L N xi)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← hd',
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

set_option maxHeartbeats 8000000 in
theorem dickson_curve_dimension
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    topologicalKrullDim Xc = 1 := by
  letI : IsIntegral Xc := glued_curve_integral L N g xi hd hs
  letI : IsProper sc := glued_curve_absolute_proper L N g xi hd
  obtain ⟨hA, _, _⟩ := glued_curve_integral_charts L N g xi hd hs
  letI : IsDomain (affineCoordinateRing L N xi) := hA
  exact (Stacks.Duality.Lichtenbaum.topologicalKrullDim_eq_of_isOpenImmersion L
    (curveAffineChartInclusion L N g xi hd) sc).trans
      (dickson_affine_krull_dim L N xi)

set_option maxHeartbeats 8000000 in
theorem dickson_smooth_projective_curve
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    Faltings.IsSmoothProjectiveCurve L sc := by
  letI : IsIntegral Xc := glued_curve_integral L N g xi hd hs
  letI : IsProper sc := glued_curve_absolute_proper L N g xi hd
  letI : Smooth sc := glued_curve_smooth L N g xi hd hs
  letI : IsVariety L sc := { }
  letI : IsCurve L sc := { topologicalKrullDim_eq_one :=
    dickson_curve_dimension L N g xi hd hs }
  letI : IsProjectiveVariety L sc :=
    (isProjectiveVariety_iff_isProjectiveMorphism L sc).2
      (isProjectiveMorphism_of_isProper_of_isCurve L sc)
  letI : SmoothOfRelativeDimension 1 sc :=
    AlgebraicGeometry.smoothOfRelativeDimension_one_of_isCurve L sc
  letI : GeometricallyIrreducible sc :=
    Stacks.RigidifiedPicard.geometricallyIrreducible_of_isCurve_of_section L sc pc
      (curve_branch_base_point_section L N g xi hd)
  letI : GeometricallyIntegral sc := Stacks.AbelMap.geometricallyIntegral_of_smooth sc
  exact { }

/-- An actual Jacobian of the separable Dickson model, with no assumed
smooth-projective-curve instance in the statement. -/
theorem dickson_jacobian_of_separable
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    letI := dickson_smooth_projective_curve L N g xi hd hs
    Nonempty (Faltings.Jacobian L sc) := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  exact dickson_jacobian_exists L N g xi hd

/-- The Jacobian dimension equals the external geometric genus definition.
The comparison of that definition with the existing Paper II H¹ computation
is a separate fidelity obligation. -/
theorem dickson_jacobian_dimension
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    letI := dickson_smooth_projective_curve L N g xi hd hs
    topologicalKrullDim (dicksonJacobian L N g xi hd).J.left =
      (genus sc : WithBot ℕ∞) := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  exact Faltings.Jacobian.topologicalKrullDim_eq_genus
    (dicksonCurveWithDegreeOneDivisor L N g xi hd) (dicksonJacobian L N g xi hd)

end
end PaperIIExternal

#print axioms PaperIIExternal.dickson_branch_point_closed
#print axioms PaperIIExternal.dickson_branch_point_degree
#print axioms PaperIIExternal.dicksonDegreeOneDivisor
#print axioms PaperIIExternal.dickson_divisor_degree
#print axioms PaperIIExternal.dicksonCurveWithDegreeOneDivisor
#print axioms PaperIIExternal.dickson_jacobian_exists
#print axioms PaperIIExternal.dicksonJacobian

#print axioms PaperIIExternal.dickson_affine_krull_dim
#print axioms PaperIIExternal.dickson_curve_dimension
#print axioms PaperIIExternal.dickson_smooth_projective_curve
#print axioms PaperIIExternal.dickson_jacobian_of_separable
#print axioms PaperIIExternal.dickson_jacobian_dimension



/-! Exact specialization to the existing Dickson curve and chosen
Jacobian. The generic finite locally free rank hypothesis is discharged
by actual_old_denominator_rank, not postulated. -/
namespace PaperIIExternal.ActualRank
open PaperIIExternal.RelativeNorm
open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group

def actualDicksonJacobian
    (L : Type u) [Field L] [CharZero L] (N g : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    letI := dickson_smooth_projective_curve L N g xi hd hs
    Faltings.Jacobian L (gluedCurveStructure L N g xi hd) := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  exact dicksonJacobian L N g xi hd

section Old
variable (L : Type u) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
variable (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
variable (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)
local notation "sX" => gluedCurveStructure L (n*(2*k+1)) g xi hd
local notation "sY" => gluedCurveStructure L n h xi he
local notation "JX" => actualDicksonJacobian L (n*(2*k+1)) g xi hd hs
local notation "JY" => actualDicksonJacobian L n h xi he ht
local notation "q" => actualOldDenominatorMorphism L n k g h xi hd he hs
local notation "hq" => actual_old_denominator_over_base L n k g h xi hd he hs
local notation "σX" => curveBranchBasePoint L (n*(2*k+1)) g xi hd
local notation "σY" => curveBranchBasePoint L n h xi he
local notation "hσX" => curve_branch_base_point_section L (n*(2*k+1)) g xi hd
local notation "hσY" => curve_branch_base_point_section L n h xi he

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
def actualDicksonJacobianNorm :
    letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
    letI := dickson_smooth_projective_curve L n h xi he ht
    (JX).J ⟶ (JY).J := by
  letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
  letI := dickson_smooth_projective_curve L n h xi he ht
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  exact jacobianNorm sX sY q hq (2*k+1) (by omega) JX JY σX hσX

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
def actualDicksonJacobianPullback :
    letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
    letI := dickson_smooth_projective_curve L n h xi he ht
    (JY).J ⟶ (JX).J := by
  letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
  letI := dickson_smooth_projective_curve L n h xi he ht
  exact jacobianPullback sX sY q hq JX JY σY hσY

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem actual_dickson_jacobian_norm_pullback :
    letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
    letI := dickson_smooth_projective_curve L n h xi he ht
    letI := (JY).grpObj
    actualDicksonJacobianPullback L n k g h xi hd he hs ht ≫
      actualDicksonJacobianNorm L n k g h xi hd he hs ht =
        (𝟙 (JY).J) ^ ((2*k+1 : ℕ) : ℤ) := by
  letI := dickson_smooth_projective_curve L (n*(2*k+1)) g xi hd hs
  letI := dickson_smooth_projective_curve L n h xi he ht
  letI := actual_old_denominator_rank L n k g h xi hd he hs ht
  letI := (JY).grpObj
  -- Elaborate the general identity without the expensive specialized
  -- expected type; reduce only the two wrappers, not the curve geometry.
  have hmul := jacobian_norm_pullback_multiplication sX sY JX JY σX hσX q hq
    (2*k+1) (by omega) σY hσY
  dsimp only [actualDicksonJacobianPullback, actualDicksonJacobianNorm]
  exact hmul

end Old
end
end PaperIIExternal.ActualRank
#print axioms PaperIIExternal.ActualRank.actualDicksonJacobian
#print axioms PaperIIExternal.ActualRank.actualDicksonJacobianNorm
#print axioms PaperIIExternal.ActualRank.actualDicksonJacobianPullback
#print axioms PaperIIExternal.ActualRank.actual_dickson_jacobian_norm_pullback
