/-! Appended to the external Jacobian source after its actual Jacobian
construction. Compare the two genuine cohomology models, including the
coefficient action. No assumed linear equivalence or genus equality. -/
namespace PaperIIExternal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Opposite TopologicalSpace Polynomial
open PaperIIClean.Manuscript.ToricGeometry
open AlgebraicGeometry.CohomologyScalars
open Stacks.Cohomology.HypercoveringModules
noncomputable section
universe u
variable {X : Scheme.{u}}
local notation "M" => SheafOfModules.unit X.ringCatSheaf
local notation "A" => schemeAdditiveStructureSheaf X
local notation "U" => (⊤ : X.Opens)
local instance : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  hasExt_of_enoughInjectives _

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
theorem scalarEndo_forget_eq (r : Γ(X,⊤)) :
    (SheafOfModules.toSheaf X.ringCatSheaf).map (scalarEndo M r) =
      structureSheafScalarEnd X r := by
  apply Sheaf.hom_ext
  ext V x
  letI := globalSectionsLinear X
  have h := Stacks.SheafOfModules.smul_val_app X.ringCatSheaf
    (X.ringCatSheaf.obj.obj (op U)) U isTerminalTop (RingHom.id _)
    (show X.ringCatSheaf.obj.obj (op U) from r) (𝟙 M) V x
  change ↥(X.presheaf.obj V) at x
  change (scalarEndo M r).val.app V x = scalarSectionAt X r V.unop * x
  change (scalarEndo M r).val.app V x =
    X.presheaf.map (isTerminalTop.from V.unop).op r * x at h
  have he : isTerminalTop.from V.unop = (homOfLE le_top : V.unop ⟶ U) :=
    Subsingleton.elim _ _
  rw [he] at h
  exact h

variable (L : Type u) [Field L] (f : X ⟶ Spec (CommRingCat.of L))

/-- The comparison of the actual underlying abelian cohomology groups. -/
def actualCohomologyAddEquiv :
    cohomologyOverField L f M 1 ≃+ (A).H' 1 U :=
  (toHgroup L f M 1).trans
    (hgroupIsoSheafCohomology M U 0).addCommGroupIsoToAddEquiv

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem actualCohomologyAddEquiv_smul (a : L) (v : cohomologyOverField L f M 1) :
    letI := actualCohomologyModule X (structuralCoefficient f) U 1
    actualCohomologyAddEquiv L f (a • v) = a • actualCohomologyAddEquiv L f v := by
  letI := actualCohomologyModule X (structuralCoefficient f) U 1
  have hk : fieldScalar L f a = structuralCoefficient f a := by
    have h := congrArg (fun r : L →+* Γ(X,⊤) => r a)
      (comp_appTop_hom_eq_comp_appLE_hom' L f)
    exact h.symm
  have hn := ConcreteCategory.congr_hom
    (hgroupIsoSheafCohomology_hom_naturality
      (scalarEndo M (fieldScalar L f a)) U 0) (toHgroup L f M 1 v)
  change (hgroupIsoSheafCohomology M U 0).hom (toHgroup L f M 1 (a • v)) = _
  rw [toHgroup_smul]
  refine hn.trans ?_
  rw [scalarEndo_forget_eq, hk]
  rfl

/-- The comparison is linear for the actual structural coefficient ring map,
not merely an additive isomorphism. -/
def actualCohomologyLinearEquiv :
    letI := actualCohomologyModule X (structuralCoefficient f) U 1
    cohomologyOverField L f M 1 ≃ₗ[L] (A).H' 1 U := by
  letI := actualCohomologyModule X (structuralCoefficient f) U 1
  exact { actualCohomologyAddEquiv L f with
          map_smul' := actualCohomologyAddEquiv_smul L f }

variable [CharZero L]
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem external_genus_eq_actual (N g : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2) :
    genus (gluedCurveStructure L N g xi hd) =
      actualCurveHOneDimension L N g xi hd := by
  let sc := gluedCurveStructure L N g xi hd
  rw [genus_eq_finrank_structureSheafCohomology,
    (structureSheafCohomologyIsoCohomologyOverField L sc 1).toLinearEquiv.finrank_eq]
  letI : Module L ((schemeAdditiveStructureSheaf
      (gluedQuotientCurve L N g xi hd)).H' 1 ⊤) :=
    actualCohomologyModule (gluedQuotientCurve L N g xi hd)
      (structuralCoefficient sc) ⊤ 1
  exact (actualCohomologyLinearEquiv L sc).finrank_eq

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem dickson_jacobian_dimension_exact (N g : ℕ) (xi : ℚ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    letI := dickson_smooth_projective_curve L N g xi hd hs
    topologicalKrullDim (dicksonJacobian L N g xi hd).J.left = (g : WithBot ℕ∞) := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  rw [dickson_jacobian_dimension L N g xi hd hs,
    external_genus_eq_actual L N g xi hd,
    (actual_smooth_proper_integral_genus L N g xi hd hs).2.2.2]

end
end PaperIIExternal
#print axioms PaperIIExternal.scalarEndo_forget_eq
#print axioms PaperIIExternal.actualCohomologyAddEquiv
#print axioms PaperIIExternal.actualCohomologyAddEquiv_smul
#print axioms PaperIIExternal.actualCohomologyLinearEquiv
#print axioms PaperIIExternal.external_genus_eq_actual
#print axioms PaperIIExternal.dickson_jacobian_dimension_exact
