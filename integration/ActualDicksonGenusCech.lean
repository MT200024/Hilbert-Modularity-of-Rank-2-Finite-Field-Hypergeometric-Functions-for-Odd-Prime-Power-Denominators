import ActualDicksonJacobianModel
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.CohomologyComparison
import StacksFrontier.AlgebraicGeometry.TwoAffineCech.Fibre

/-! Proposition #15: connect the external definition of genus to the
alternating Cech cokernel on the actual two affine charts. The remaining
comparison of this cokernel with the already computed explicit Laurent
cokernel is not assumed or asserted here. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PaperIIClean.Manuscript.ToricGeometry
namespace PaperIIExternal
noncomputable section
universe u

variable (L : Type u) [Field L] [CharZero L] (N g : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "sc" => gluedCurveStructure L N g xi hd

def dicksonGenusCover (i : Stacks.TwoAffineCech.Cover.{u}) :
    (gluedQuotientCurve L N g xi hd).Opens :=
  if i.down = 0 then (curveAffineChartInclusion L N g xi hd).opensRange
  else (curveInfinityChartInclusion L N g xi hd).opensRange

local notation "U" => dicksonGenusCover L N g xi hd

private theorem dickson_genus_cover_top : (⊤ : (Xc).Opens) = ⨆ i, U i := by
  apply le_antisymm
  · rw [← curve_affine_open_cover L N g xi hd]
    apply sup_le
    · simpa [dicksonGenusCover] using
        (le_iSup U (ULift.up (0 : Fin 2)))
    · simpa [dicksonGenusCover] using
        (le_iSup U (ULift.up (1 : Fin 2)))
  · exact le_top

private theorem dickson_genus_cover_affine (i : Stacks.TwoAffineCech.Cover.{u}) :
    IsAffineOpen (U i) := by
  rcases i with ⟨i⟩
  obtain ⟨h0, h1, _⟩ := curve_affine_cover_acyclic_prerequisites L N g xi hd
  fin_cases i
  · simpa [dicksonGenusCover] using h0
  · simpa [dicksonGenusCover] using h1

set_option maxHeartbeats 4000000 in
theorem dickson_genus_eq_alternating_cech_cokernel :
    genus sc =
      Module.finrank L
        ((Stacks.Cech.alternatingCechModuleComplex sc U
          (SheafOfModules.unit (Xc).ringCatSheaf)).X 1 ⧸
          LinearMap.range (Stacks.TwoAffineCech.cechD sc U
            (SheafOfModules.unit (Xc).ringCatSheaf))) := by
  letI : IsProper sc := glued_curve_absolute_proper L N g xi hd
  letI : IsSeparated sc := inferInstance
  let F : (Xc).Modules := SheafOfModules.unit (Xc).ringCatSheaf
  letI : F.IsQuasicoherent := by dsimp only [F]; infer_instance
  rw [genus_eq_finrank_structureSheafCohomology]
  calc
    Module.finrank L (structureSheafCohomology sc 1) =
        Module.finrank L (cohomologyOverField L sc F 1) :=
      (structureSheafCohomologyIsoCohomologyOverField L sc 1).toLinearEquiv.finrank_eq
    _ = _ :=
      ((eqToIso (Stacks.TwoAffineCech.cohomologyOverField_eq sc F 1)) ≪≫
        Stacks.TwoAffineCech.cohomologyOneIso sc U F
          (dickson_genus_cover_top L N g xi hd)
          (dickson_genus_cover_affine L N g xi hd)).toLinearEquiv.finrank_eq

set_option maxHeartbeats 4000000 in
theorem dickson_jacobian_dimension_eq_alternating_cech_cokernel
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    letI := dickson_smooth_projective_curve L N g xi hd hs
    topologicalKrullDim (dicksonJacobian L N g xi hd).J.left =
      (↑(Module.finrank L
        ((Stacks.Cech.alternatingCechModuleComplex sc U
          (SheafOfModules.unit (Xc).ringCatSheaf)).X 1 ⧸
          LinearMap.range (Stacks.TwoAffineCech.cechD sc U
            (SheafOfModules.unit (Xc).ringCatSheaf)))) : WithBot ℕ∞) := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  exact (dickson_jacobian_dimension L N g xi hd hs).trans
    (congrArg (fun n : ℕ => (n : WithBot ℕ∞))
      (dickson_genus_eq_alternating_cech_cokernel L N g xi hd))

end
end PaperIIExternal

#print axioms PaperIIExternal.dickson_genus_eq_alternating_cech_cokernel

#print axioms PaperIIExternal.dickson_jacobian_dimension_eq_alternating_cech_cokernel
