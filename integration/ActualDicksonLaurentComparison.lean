import DicksonTwoChartBoundary

open AlgebraicGeometry CategoryTheory Opposite
open PaperIIClean.Manuscript.ToricGeometry
open PaperIIExternal.TwoChart
namespace PaperIIExternal
noncomputable section
universe u
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (L : Type u) [Field L] [CharZero L] (N g : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "sc" => gluedCurveStructure L N g xi hd
local notation "U" => dicksonGenusCover L N g xi hd
local notation "i0" => curveAffineChartInclusion L N g xi hd
local notation "i1" => curveInfinityChartInclusion L N g xi hd
local notation "A" => i0 ''ᵁ ⊤
local notation "B" => i1 ''ᵁ ⊤
-- Elaborate the composite open image as an ordinary typed term, not a quotation.
private abbrev dicksonOverlapOpen : (Xc).Opens :=
  (affineOverlapInclusion L N xi ≫ i0) ''ᵁ ⊤
local notation "O" => dicksonOverlapOpen L N g xi hd
local notation "T" => CechCochains.inter U edge.val
private abbrev dicksonStructureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf
private abbrev dicksonStructurePresheaf (X : Scheme.{u}) := X.presheaf
local notation "F" => dicksonStructureModule (Xc)
local notation "C" => Stacks.Cech.alternatingCechModuleComplex sc U (F)
local notation "D" => Stacks.TwoAffineCech.cechD sc U (F)

private theorem left_face_open : (A) = CechCochains.inter U (face 1) := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  change (U) (ULift.up (0 : Fin 2)) = ⨅ j : Fin 1, (U) (face 1 j)
  apply le_antisymm
  · apply le_iInf
    intro j
    fin_cases j
    exact le_rfl
  · exact iInf_le (fun j : Fin 1 => (U) (face 1 j)) 0

private theorem right_face_open : (B) = CechCochains.inter U (face 0) := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  change (U) (ULift.up (1 : Fin 2)) = ⨅ j : Fin 1, (U) (face 0 j)
  apply le_antisymm
  · apply le_iInf
    intro j
    fin_cases j
    exact le_rfl
  · exact iInf_le (fun j : Fin 1 => (U) (face 0 j)) 0

private theorem edge_open : (O) = (T) := by
  unfold dicksonOverlapOpen
  rw [curve_actual_open_intersection L N g xi hd, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange]
  change (U) (ULift.up (0 : Fin 2)) ⊓ (U) (ULift.up (1 : Fin 2)) =
    ⨅ j : Fin 2, (U) (ULift.up j)
  apply le_antisymm
  · apply le_iInf
    intro j
    fin_cases j
    · exact inf_le_left
    · exact inf_le_right
  · exact le_inf (iInf_le _ 0) (iInf_le _ 1)

local instance dicksonOverlapAlgebra : Algebra L Γ(Xc,O) :=
  transportedSectionAlgebra L (curveOverlapSectionIso L N g xi hd)

def dicksonEdgeMap : (C).X 1 →ₗ[L] Γ(Xc,O) where
  toFun b := restrictSection (X := Xc) (edge_open L N g xi hd).le (readEdge sc U b)
  map_add' b c := by
    let h := (edge_open L N g xi hd).le
    let r : Γ(Xc,T) →+* Γ(Xc,O) :=
      ((Xc).presheaf.map (homOfLE h).op).hom
    change r (readEdge sc U b + readEdge sc U c) =
      r (readEdge sc U b) + r (readEdge sc U c)
    exact map_add r _ _
  map_smul' c b := by
    let h := (edge_open L N g xi hd).le
    -- Use the underlying typed ring hom, not a coercion through an opaque presheaf.
    let r : Γ(Xc,T) →+* Γ(Xc,O) :=
      ((Xc).presheaf.map (homOfLE h).op).hom
    change r (scalarSectionAt (Xc) (structuralCoefficient sc c) (T) *
      readEdge sc U b) = c • r (readEdge sc U b)
    have hr : r (scalarSectionAt (Xc) (structuralCoefficient sc c) (T)) =
        scalarSectionAt (Xc) (structuralCoefficient sc c) (O) :=
      scalar_section_restriction (Xc) (structuralCoefficient sc c) (homOfLE h)
    rw [map_mul, hr, curve_structural_coefficient_compatibility L N g xi hd]
    -- The scalar action is multiplication by the transported coefficient by definition;
    -- do not invoke the older integral-curve section theorem here.
    rfl

theorem dicksonEdgeMap_bijective :
    Function.Bijective (dicksonEdgeMap L N g xi hd) :=
  (restrict_eq_bijective (X := Xc) (edge_open L N g xi hd)).comp
    (readEdge_bijective sc U)

theorem dickson_boundary_image (b : (C).X 1) :
    b ∈ LinearMap.range (D) ↔
      dicksonEdgeMap L N g xi hd b ∈ sheafCechImage L N g xi hd := by
  rw [boundary_iff sc U b (left_face_open L N g xi hd) (right_face_open L N g xi hd)
    (edge_open L N g xi hd) (affine_image_top_subset (affineOverlapInclusion L N xi) i0)
    (curve_infinity_section_subset L N g xi hd)]
  unfold sheafCechImage
  constructor
  · rintro ⟨x,y,h⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,?_⟩
    rw [sheaf_affine_restriction_is_actual, sheaf_infinity_restriction_is_actual]
    exact h
  · intro h
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,he⟩ := Submodule.mem_sup.mp h
    rw [sheaf_affine_restriction_is_actual, sheaf_infinity_restriction_is_actual] at he
    exact ⟨x,y,he⟩

def dicksonAlternatingLaurentEquiv :
    ((C).X 1 ⧸ LinearMap.range (D)) ≃ₗ[L]
      (affineOverlapRing L N xi ⧸ actualCechImage L N xi g hd) := by
  let p : (C).X 1 →ₗ[L] ↥(Finsupp.supported L L (cechLaurentGap g)) :=
    (sheafCechGapProjection L N g xi hd).comp (dicksonEdgeMap L N g xi hd)
  have hp : Function.Surjective p :=
    (sheaf_cech_gap_surjective L N g xi hd).comp (dicksonEdgeMap_bijective L N g xi hd).2
  have hk : LinearMap.ker p = LinearMap.range (D) := by
    ext b
    rw [dickson_boundary_image, ← sheaf_cech_gap_kernel]
    rfl
  -- Follow the explicit instantiation in sheafCechCokernelEquiv.
  have he := @cech_quotient_equiv_nonempty L ((C).X 1)
    (↥(Finsupp.supported L L (cechLaurentGap g)))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (LinearMap.range (D)) p hp hk
  let e : ((C).X 1 ⧸ LinearMap.range (D)) ≃ₗ[L]
      ↥(Finsupp.supported L L (cechLaurentGap g)) := Classical.choice he
  exact (e.trans ((cechGapSupportedEquiv L g).trans (cechGapIndexEquiv L g))).trans
    (actualCechCokernelEquiv L N xi g hd).symm

theorem dickson_genus_exact : genus sc = g := by
  rw [dickson_genus_eq_alternating_cech_cokernel L N g xi hd]
  exact (dicksonAlternatingLaurentEquiv L N g xi hd).finrank_eq.trans
    (actual_cech_cokernel_dimension L N xi g hd)

theorem dickson_jacobian_dimension_exact
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    letI := dickson_smooth_projective_curve L N g xi hd hs
    topologicalKrullDim (dicksonJacobian L N g xi hd).J.left = (g : WithBot ℕ∞) := by
  letI := dickson_smooth_projective_curve L N g xi hd hs
  exact (dickson_jacobian_dimension L N g xi hd hs).trans
    (congrArg (fun n : ℕ => (n : WithBot ℕ∞)) (dickson_genus_exact L N g xi hd))

end
end PaperIIExternal

#print axioms PaperIIExternal.dicksonEdgeMap
#print axioms PaperIIExternal.dicksonEdgeMap_bijective
#print axioms PaperIIExternal.dickson_boundary_image
#print axioms PaperIIExternal.dicksonAlternatingLaurentEquiv
#print axioms PaperIIExternal.dickson_genus_exact
#print axioms PaperIIExternal.dickson_jacobian_dimension_exact
