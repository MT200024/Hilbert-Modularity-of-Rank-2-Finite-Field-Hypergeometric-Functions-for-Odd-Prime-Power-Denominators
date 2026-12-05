import ExternalJacobian
import PaperIIClean.Focused34ToricFactor
import PaperIIClean.ActualEulerScheme

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
noncomputable section
universe u

namespace PaperIIExternal
/-- Convert Mordell's actual Jacobian to the exact abelian-variety
record used in Paper II. The dimension is obtained from the checked
Mordell genus theorem, not postulated independently. -/
def jacobianAbelianData (k : Type u) [Field k]
    (X : Faltings.CurveWithDegreeOneDivisor k) (d : ℕ)
    (hd : topologicalKrullDim (jacobianOfCurve k X).J.left = (d : WithBot ℕ∞)) :
    AbelianVarietyData k := by
  let J := jacobianOfCurve k X
  letI := J.grpObj
  letI := J.isAbelianVariety
  letI : IsCommMonObj J.J :=
    isCommMonObj_of_isProper_of_geometricallyIntegral k J.J
  exact {
    G := CommGrp.mk J.J
    proper := jacobian_proper k X
    smooth := jacobian_smooth k X
    connected := jacobian_connected k X
    dim := d
    dim_eq := hd }

theorem jacobianAbelianData_underlying (k : Type u) [Field k]
    (X : Faltings.CurveWithDegreeOneDivisor k) (d : ℕ)
    (hd : topologicalKrullDim (jacobianOfCurve k X).J.left = (d : WithBot ℕ∞)) :
    (jacobianAbelianData k X d hd).G.X = (jacobianOfCurve k X).J := rfl

-- The actual Euler curve must supply X, with its exact structure morphism,
-- projectivity, geometric integrality, relative dimension and degree-one
-- divisor. No independent Jacobian existence premise is required here.
end PaperIIExternal

#print axioms PaperIIExternal.jacobianAbelianData
#print axioms PaperIIExternal.jacobianAbelianData_underlying
