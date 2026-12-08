/-! Appended after the actual Dickson Jacobian construction.
The branch point supplies an actual point over every test scheme, so the
Mordell comparison with the degree-zero Picard functor is an isomorphism
on all test schemes, not merely an assumed pointed test family.
This is not yet the geometric norm or the primitive abelian subvariety. -/
namespace PaperIIExternal
open AlgebraicGeometry CategoryTheory Opposite Polynomial
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
universe u
variable (L : Type u) [Field L] [CharZero L] (N g : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "sc" => gluedCurveStructure L N g xi hd
local notation "pc" => curveBranchBasePoint L N g xi hd

/-- The rational branch section of the actual glued curve gives a point
over every test scheme. -/
def dicksonPointOver (T : Over (Spec (CommRingCat.of L))) :
    T ⟶ Over.mk sc :=
  Over.homMk (T.hom ≫ pc) (by
    change (T.hom ≫ pc) ≫ sc = T.hom
    rw [Category.assoc, curve_branch_base_point_section L N g xi hd, Category.comp_id])

/-- Pointwise representability of the actual degree-zero relative Picard
functor, by the previously constructed actual Jacobian. -/
theorem dickson_picard_representation_isIso_app
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable)
    (T : Over (Spec (CommRingCat.of L))) :
    letI := dickson_smooth_projective_curve L N g xi hd hs
    IsIso ((dicksonJacobian L N g xi hd).ι.app (op T)) := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  exact (dicksonJacobian L N g xi hd).isIso_app T
    ⟨dicksonPointOver L N g xi hd T⟩

/-- The actual degree-zero Picard functor is represented by the same
Jacobian on all test schemes over the base. -/
def dicksonPicardRepresentation
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    letI := dickson_smooth_projective_curve L N g xi hd hs
    Faltings.relativePicZeroFunctor L sc ⋙ forget AddCommGrpCat ≅
      yoneda.obj (dicksonJacobian L N g xi hd).J := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  let J := dicksonJacobian L N g xi hd
  exact NatIso.ofComponents (fun T => by
    letI := dickson_picard_representation_isIso_app L N g xi hd hs T.unop
    exact asIso (J.ι.app T)) (fun f => J.ι.naturality f)

end
end PaperIIExternal
#print axioms PaperIIExternal.dicksonPointOver
#print axioms PaperIIExternal.dickson_picard_representation_isIso_app
#print axioms PaperIIExternal.dicksonPicardRepresentation
