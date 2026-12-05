/-! Appended to the Stage 7 Generatedjacobian source after the exact
ExternalDicksonJacobian definitions. The workflow adds the two imports
before elaborating this fragment. No independent Jacobian or genus
existence hypothesis is introduced. -/

namespace PaperIIExternal
open AlgebraicGeometry CategoryTheory Polynomial
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
universe u

variable (L : Type u) [Field L] [CharZero L] (N g : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
variable (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable)

local notation "sc" => gluedCurveStructure L N g xi hd

/-- The actual Jacobian of the separable manuscript Dickson curve as a
commutative group scheme. Reuses the degree-one point, curve properties
and Mordell existence construction from ExternalDicksonJacobian. -/
def dicksonJacobianGroup : CommGrp (Over (Spec (CommRingCat.of L))) := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  let J := dicksonJacobian L N g xi hd
  letI := J.grpObj
  letI := J.isAbelianVariety
  letI : IsCommMonObj J.J :=
    isCommMonObj_of_isProper_of_geometricallyIntegral J.J
  exact CommGrp.mk J.J

/-- Geometric properties match the fields of Paper II's AbelianVarietyData.
The genus comparison with the manuscript integer g is deliberately
not assumed or claimed by this declaration. -/
theorem dicksonJacobianGroup_geometry :
    IsProper (dicksonJacobianGroup L N g xi hd hs).X.hom ∧
    Smooth (dicksonJacobianGroup L N g xi hd hs).X.hom ∧
    GeometricallyConnected (dicksonJacobianGroup L N g xi hd hs).X.hom ∧
    topologicalKrullDim (dicksonJacobianGroup L N g xi hd hs).X.left =
      (genus sc : WithBot ℕ∞) := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  let J := dicksonJacobian L N g xi hd
  letI := J.grpObj
  letI := J.isAbelianVariety
  change IsProper J.J.hom ∧ Smooth J.J.hom ∧
    GeometricallyConnected J.J.hom ∧
    topologicalKrullDim J.J.left = (genus sc : WithBot ℕ∞)
  exact ⟨inferInstance, smooth_of_isAbelianVariety L J.J,
    geometricallyConnected_of_isAbelianVariety L J.J,
    dickson_jacobian_dimension L N g xi hd hs⟩

end
end PaperIIExternal
#print axioms PaperIIExternal.dicksonJacobianGroup
#print axioms PaperIIExternal.dicksonJacobianGroup_geometry
