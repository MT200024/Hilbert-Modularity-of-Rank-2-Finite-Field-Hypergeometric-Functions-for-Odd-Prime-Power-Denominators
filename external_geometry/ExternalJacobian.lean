import Mordell.Jacobian.Existence
import Mordell.Jacobian.Dimension
import Mordell.Jacobian.BaseChange
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVarietyEquivalentDefinitions

open AlgebraicGeometry CategoryTheory Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
universe u

namespace PaperIIExternal
/-- The actual Jacobian of the supplied curve, not an arbitrary abelian variety.
The degree-one divisor and smooth projective curve data must be proved for the
manuscript curve. The existence proof is imported from pinned Mordell. -/
def jacobianOfCurve (k : Type u) [Field k] (X : Faltings.CurveWithDegreeOneDivisor k) :
    Faltings.Jacobian k X.f :=
  Classical.choice (Faltings.Jacobian.nonempty_and_existsUnique_iso k X).1

theorem jacobian_proper (k : Type u) [Field k] (X : Faltings.CurveWithDegreeOneDivisor k) :
    IsProper (jacobianOfCurve k X).J.hom := by
  letI := (jacobianOfCurve k X).isAbelianVariety
  infer_instance

theorem jacobian_smooth (k : Type u) [Field k] (X : Faltings.CurveWithDegreeOneDivisor k) :
    Smooth (jacobianOfCurve k X).J.hom := by
  letI := (jacobianOfCurve k X).isAbelianVariety
  exact smooth_of_isAbelianVariety k _

theorem jacobian_connected (k : Type u) [Field k] (X : Faltings.CurveWithDegreeOneDivisor k) :
    GeometricallyConnected (jacobianOfCurve k X).J.hom := by
  letI := (jacobianOfCurve k X).isAbelianVariety
  exact geometricallyConnected_of_isAbelianVariety k _

end PaperIIExternal

#print axioms Faltings.Jacobian.nonempty_and_existsUnique_iso
#print axioms Faltings.Jacobian.topologicalKrullDim_eq_genus
#print axioms Faltings.Jacobian.exists_baseChange
#print axioms PaperIIExternal.jacobianOfCurve
#print axioms PaperIIExternal.jacobian_proper
#print axioms PaperIIExternal.jacobian_smooth
#print axioms PaperIIExternal.jacobian_connected
