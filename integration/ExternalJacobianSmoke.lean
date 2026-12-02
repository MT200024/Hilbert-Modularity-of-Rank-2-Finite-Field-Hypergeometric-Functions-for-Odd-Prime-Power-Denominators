import Mordell.Jacobian.Existence
import Mordell.Jacobian.Dimension
import Mordell.Jacobian.BaseChange
import Mordell.AlgebraicGeometry.PicardPullback

/-! External compatibility probe, not a manuscript certificate.
The curve and degree-one divisor are explicit mathematical inputs;
the actual Dickson quotient must still satisfy them. -/
open AlgebraicGeometry CategoryTheory

universe u
namespace PaperIIExternal

theorem jacobian_exists (k : Type u) [Field k]
    (X : Faltings.CurveWithDegreeOneDivisor k) :
    Nonempty (Faltings.Jacobian k X.f) :=
  (Faltings.Jacobian.nonempty_and_existsUnique_iso k X).1

end PaperIIExternal

#print axioms Faltings.Jacobian.nonempty_and_existsUnique_iso
#print axioms Faltings.Jacobian.topologicalKrullDim_eq_genus
#print axioms Faltings.Jacobian.exists_baseChange
#print axioms Faltings.schemePullbackClassHom_comp_left
#print axioms PaperIIExternal.jacobian_exists
