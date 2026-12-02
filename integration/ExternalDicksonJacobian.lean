import PaperIIClean.CompletedCuspParity
import Mordell.Jacobian.Existence
import Mordell.Jacobian.Dimension
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardClosedSubscheme

/-! Actual Dickson quotient specialization of the external Jacobian construction.
The three remaining geometric class hypotheses must be established on this
particular curve; this file does not declare them as axioms or claim #15/#16.
The rational divisor is constructed from the existing branch-point section.
-/

open AlgebraicGeometry CategoryTheory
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
    sc.residueDegree (GenusOne.point pc) = 1 := by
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
      (fun x n => n * (sc.residueDegree x.1 : ℤ)) = 1 := by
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

end
end PaperIIExternal

#print axioms PaperIIExternal.dickson_branch_point_closed
#print axioms PaperIIExternal.dickson_branch_point_degree
#print axioms PaperIIExternal.dicksonDegreeOneDivisor
#print axioms PaperIIExternal.dickson_divisor_degree
#print axioms PaperIIExternal.dicksonCurveWithDegreeOneDivisor
#print axioms PaperIIExternal.dickson_jacobian_exists
#print axioms PaperIIExternal.dicksonJacobian
