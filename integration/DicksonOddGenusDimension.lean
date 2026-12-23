import ActualDicksonLaurentComparison
import PaperIIClean.DicksonCuspFactorization

open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
namespace PaperIIExternal
noncomputable section
universe u
variable (L : Type u) [Field L] [CharZero L] (N : ℕ) (xi : ℚ) (ho : Odd N)
include ho

theorem dickson_odd_branch_degree :
    (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree =
      2 * ((N - 1) / 2) + 2 := by
  obtain ⟨k,hk⟩ := ho
  have hn : 0 < N := by omega
  obtain ⟨hm,hd⟩ := PaperIIClean.Module28.shifted_D L hn (4 * (xi : L) - 2)
  unfold PaperIIClean.Module42.manuscriptBranch
  have eq : PaperIIClean.Module26.D L N + C 2 - C (4 * (xi : L)) =
      PaperIIClean.Module26.D L N - C (4 * (xi : L) - 2) := by
    rw [map_sub]
    abel
  rw [eq,natDegree_mul (monic_X_sub_C (2 : L)).ne_zero hm.ne_zero,natDegree_X_sub_C,hd]
  omega

local notation "d" => dickson_odd_branch_degree L N xi ho
local notation "m" => ((N - 1) / 2)

set_option maxHeartbeats 12000000 in
theorem dickson_odd_genus_and_dimension
    (hs : (PaperIIClean.Module42.manuscriptBranch L N xi).Separable) :
    letI := dickson_smooth_projective_curve L N m xi d hs
    genus (gluedCurveStructure L N m xi d) = (N - 1) / 2 ∧
      topologicalKrullDim (dicksonJacobian L N m xi d).J.left =
        (((N - 1) / 2 : ℕ) : WithBot ℕ∞) := by
  letI := dickson_smooth_projective_curve L N m xi d hs
  exact ⟨dickson_genus_exact L N m xi d, dickson_jacobian_dimension_exact L N m xi d hs⟩

end
end PaperIIExternal

#print axioms PaperIIExternal.dickson_odd_branch_degree
#print axioms PaperIIExternal.dickson_odd_genus_and_dimension
