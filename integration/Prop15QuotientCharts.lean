import NormalizedEulerInvolution

/-! The involution exchanges the two actual Euler chart subalgebras and
preserves their common localization. All maps are restrictions of the
same field automorphism. -/
namespace PaperIIExternal.NormalizedEuler
open PaperIIExternal.DicksonQuotient
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (k : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))]
local notation "E" => EulerField K xi (2*k+1)
local notation "U" => uCoordinate K xi (2*k+1)
local notation "V" => eulerHyperellipticV K xi (2*k+1)

theorem inversion_on_V (hxi : xi ≠ 0) :
    inversionHom K xi (2*k+1) hxi V = -V / U^(2*k+1) := by
  have hc : algebraMap K E xi ≠ 0 :=
    fun e => hxi ((algebraMap K E).injective (e.trans (map_zero _).symm))
  unfold eulerHyperellipticV
  simp only [map_sub, map_mul, map_ofNat, AlgHom.commutes, inversionHom_x,
    map_add, map_one, map_pow, inversionHom_u]
  exact euler_involution_discriminant _ _ _ k (xCoordinate_ne_zero K xi (2*k+1))
    (uCoordinate_ne_zero K xi (2*k+1) (by omega)) hc (actual_euler_quadratic K xi (2*k+1))

theorem inversion_chart_coordinates (hxi : xi ≠ 0) (b : Bool) :
    inversionHom K xi (2*k+1) hxi (eulerChartU K xi (2*k+1) b) = eulerChartU K xi (2*k+1) (!b) ∧
    inversionHom K xi (2*k+1) hxi (eulerChartV K xi (2*k+1) b) = -eulerChartV K xi (2*k+1) (!b) := by
  have hu := uCoordinate_ne_zero K xi (2*k+1) (by omega)
  cases b
  · change inversionHom K xi (2*k+1) hxi U = U⁻¹ ∧ inversionHom K xi (2*k+1) hxi V = -(V / U^(2*k+1))
    exact ⟨inversionHom_u K xi (2*k+1) hxi, by rw [inversion_on_V, neg_div]⟩
  · change inversionHom K xi (2*k+1) hxi U⁻¹ = U ∧
      inversionHom K xi (2*k+1) hxi (V / U^(2*k+1)) = -V
    constructor
    · rw [map_inv₀, inversionHom_u, inv_inv]
    · rw [map_div₀, inversion_on_V, map_pow, inversionHom_u, inv_pow, div_inv_eq_mul,
        div_mul_cancel₀ _ (pow_ne_zero _ hu)]

theorem inversion_chart_mem (hxi : xi ≠ 0) (b : Bool) (y : E)
    (hy : y ∈ eulerChart K xi (2*k+1) b) :
    inversionHom K xi (2*k+1) hxi y ∈ eulerChart K xi (2*k+1) (!b) := by
  let A := eulerChart K xi (2*k+1) (!b)
  have le : eulerChart K xi (2*k+1) b ≤ A.comap (inversionHom K xi (2*k+1) hxi) := by
    change Algebra.adjoin K ({eulerChartU K xi (2*k+1) b, eulerChartV K xi (2*k+1) b} : Set E) ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change inversionHom K xi (2*k+1) hxi t ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rw [(inversion_chart_coordinates K xi k hxi b).1]
      exact Algebra.subset_adjoin (by simp)
    · rw [(inversion_chart_coordinates K xi k hxi b).2]
      exact A.neg_mem (Algebra.subset_adjoin (by simp))
  exact le hy

theorem inversion_chart_iff (hxi : xi ≠ 0) (b : Bool) (y : E) :
    inversionHom K xi (2*k+1) hxi y ∈ eulerChart K xi (2*k+1) (!b) ↔ y ∈ eulerChart K xi (2*k+1) b := by
  refine ⟨fun hy => ?_, inversion_chart_mem K xi k hxi b y⟩
  have h := inversion_chart_mem K xi k hxi (!b) _ hy
  have sq : inversionHom K xi (2*k+1) hxi (inversionHom K xi (2*k+1) hxi y) = y :=
    DFunLike.congr_fun (inversionHom_square K xi (2*k+1) hxi) y
  simpa only [sq, Bool.not_not] using h

theorem inversion_overlap_mem (hxi : xi ≠ 0) (y : E)
    (hy : y ∈ eulerChartOverlap K xi (2*k+1) false) :
    inversionHom K xi (2*k+1) hxi y ∈ eulerChartOverlap K xi (2*k+1) false := by
  let A := eulerChartOverlap K xi (2*k+1) false
  have le : A ≤ A.comap (inversionHom K xi (2*k+1) hxi) := by
    change Algebra.adjoin K (insert U (insert U⁻¹ ({V} : Set E))) ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change inversionHom K xi (2*k+1) hxi t ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · rw [inversionHom_u]
      change U⁻¹ ∈ Algebra.adjoin K (insert U (insert U⁻¹ ({V} : Set E)))
      exact Algebra.subset_adjoin (by simp)
    · rw [map_inv₀, inversionHom_u, inv_inv]
      change U ∈ Algebra.adjoin K (insert U (insert U⁻¹ ({V} : Set E)))
      exact Algebra.subset_adjoin (by simp)
    · change inversionHom K xi (2*k+1) hxi V ∈ eulerChartOverlap K xi (2*k+1) false
      rw [eulerChartOverlap_eq K xi (2*k+1) (by omega)]
      refine eulerChart_le_overlap K xi (2*k+1) true ?_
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
