import NormalizedEulerInvolution

/-! The involution exchanges the two actual Euler chart subalgebras and
preserves their common localization. All maps are restrictions of the
same field automorphism. -/
namespace PaperIIExternal.NormalizedEuler
open PaperIIExternal.DicksonQuotient
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (k : ℕ)
local notation "N" => (2*k+1)
variable [Fact (Irreducible (kummerPolynomial K xi N))]
local notation "E" => EulerField K xi N
local notation "U" => uCoordinate K xi N
local notation "V" => eulerHyperellipticV K xi N

theorem inversion_on_V (hxi : xi ≠ 0) :
    inversionHom K xi N hxi V = -V / U^N := by
  have hc : algebraMap K E xi ≠ 0 :=
    fun e => hxi ((algebraMap K E).injective (e.trans (map_zero _).symm))
  unfold eulerHyperellipticV
  simp only [map_sub, map_mul, map_ofNat, AlgHom.commutes, inversionHom_x,
    map_add, map_one, map_pow, inversionHom_u]
  exact euler_involution_discriminant _ _ _ k (xCoordinate_ne_zero K xi N)
    (uCoordinate_ne_zero K xi N (by omega)) hc (actual_euler_quadratic K xi N)

theorem inversion_chart_coordinates (hxi : xi ≠ 0) (b : Bool) :
    inversionHom K xi N hxi (eulerChartU K xi N b) = eulerChartU K xi N (!b) ∧
    inversionHom K xi N hxi (eulerChartV K xi N b) = -eulerChartV K xi N (!b) := by
  have hu := uCoordinate_ne_zero K xi N (by omega)
  cases b
  · change inversionHom K xi N hxi U = U⁻¹ ∧ inversionHom K xi N hxi V = -(V / U^N)
    exact ⟨inversionHom_u K xi N hxi, by rw [inversion_on_V, neg_div]⟩
  · change inversionHom K xi N hxi U⁻¹ = U ∧
      inversionHom K xi N hxi (V / U^N) = -V
    constructor
    · rw [map_inv₀, inversionHom_u, inv_inv]
    · rw [map_div₀, inversion_on_V, map_pow, inversionHom_u, inv_pow, div_inv_eq_mul,
        div_mul_cancel₀ _ (pow_ne_zero _ hu)]

theorem inversion_chart_mem (hxi : xi ≠ 0) (b : Bool) (y : E)
    (hy : y ∈ eulerChart K xi N b) :
    inversionHom K xi N hxi y ∈ eulerChart K xi N (!b) := by
  let A := eulerChart K xi N (!b)
  have le : eulerChart K xi N b ≤ A.comap (inversionHom K xi N hxi) := by
    unfold eulerChart
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change inversionHom K xi N hxi t ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rw [(inversion_chart_coordinates K xi k hxi b).1]
      exact Algebra.subset_adjoin (by simp)
    · rw [(inversion_chart_coordinates K xi k hxi b).2]
      exact A.neg_mem (Algebra.subset_adjoin (by simp))
  exact le hy

theorem inversion_chart_iff (hxi : xi ≠ 0) (b : Bool) (y : E) :
    inversionHom K xi N hxi y ∈ eulerChart K xi N (!b) ↔ y ∈ eulerChart K xi N b := by
  refine ⟨fun hy => ?_, inversion_chart_mem K xi k hxi b y⟩
  have h := inversion_chart_mem K xi k hxi (!b) _ hy
  have sq : inversionHom K xi N hxi (inversionHom K xi N hxi y) = y :=
    DFunLike.congr_fun (inversionHom_square K xi N hxi) y
  simpa only [sq, Bool.not_not] using h

theorem inversion_overlap_mem (hxi : xi ≠ 0) (y : E)
    (hy : y ∈ eulerChartOverlap K xi N false) :
    inversionHom K xi N hxi y ∈ eulerChartOverlap K xi N false := by
  let A := eulerChartOverlap K xi N false
  have le : A ≤ A.comap (inversionHom K xi N hxi) := by
    change Algebra.adjoin K (insert U (insert U⁻¹ ({V} : Set E))) ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change inversionHom K xi N hxi t ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · rw [inversionHom_u]
      change U⁻¹ ∈ Algebra.adjoin K (insert U (insert U⁻¹ ({V} : Set E)))
      exact Algebra.subset_adjoin (by simp)
    · rw [map_inv₀, inversionHom_u, inv_inv]
      change U ∈ Algebra.adjoin K (insert U (insert U⁻¹ ({V} : Set E)))
      exact Algebra.subset_adjoin (by simp)
    · change inversionHom K xi N hxi V ∈ eulerChartOverlap K xi N false
      rw [eulerChartOverlap_eq K xi N (by omega)]
      refine eulerChart_le_overlap K xi N true ?_
      exact inversion_chart_mem K xi k hxi false V (Algebra.subset_adjoin (by
        simp [eulerChartV]))
  exact le hy
end
end PaperIIExternal.NormalizedEuler

#print axioms PaperIIExternal.NormalizedEuler.inversion_on_V
#print axioms PaperIIExternal.NormalizedEuler.inversion_chart_coordinates
#print axioms PaperIIExternal.NormalizedEuler.inversion_chart_mem
#print axioms PaperIIExternal.NormalizedEuler.inversion_chart_iff
#print axioms PaperIIExternal.NormalizedEuler.inversion_overlap_mem
