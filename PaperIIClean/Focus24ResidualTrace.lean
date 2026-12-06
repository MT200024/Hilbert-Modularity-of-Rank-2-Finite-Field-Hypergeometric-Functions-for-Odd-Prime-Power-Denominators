import PaperIIClean.ResidualFrobeniusDensity

/-! Proposition 3.15 (#24). Compute the actual reduced character sum
using a ring reduction map, and obtain the characteristic polynomial.
The geometric trace, stable lattice, density, determinant comparison
and semisimplification correspondence must still be verified. -/
namespace PaperIIClean.Manuscript.DirectResidual
variable {F R k : Type*} [Field F] [Fintype F] [CommRing R] [Field k]
variable (p a : ℕ) [Fact (Nat.Prime p)] [CharP k p]

theorem actual_reduced_euler_trace_two
    (red : R →+* k) (A : F → R) (t : F)
    (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hzero : A 0 = 0)
    (hpow : ∀ y : F, y ≠ 0 → A y ^ (p^a) = 1)
    (hd : p ∣ Fintype.card F - 1) :
    Module7.reducedEulerSum (fun y => red (A y)) t = 2 := by
  apply Module7.reducedEulerSum_eq_two (p := p) _ t a ht ht1
  · rw [hzero, map_zero]
  · intro y hy
    rw [← map_pow, hpow y hy, map_one]
  · exact hd

theorem actual_residual_polynomial
    (red : R →+* k) (A : F → R) (t : F)
    (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hzero : A 0 = 0)
    (hpow : ∀ y : F, y ≠ 0 → A y ^ (p^a) = 1)
    (hd : p ∣ Fintype.card F - 1)
    (T : (k × k) →ₗ[k] (k × k))
    (htrace : Module18.coordTrace T =
      Module7.reducedEulerSum (fun y => red (A y)) t)
    (hdet : Module18.coordDet T = 1) :
    (Module19.coordinateMatrix T).charpoly = (Polynomial.X - 1)^2 := by
  apply (Module19.coordinate_unipotent_iff T).mpr
  exact ⟨htrace.trans (actual_reduced_euler_trace_two p a red A t ht ht1
    hzero hpow hd), hdet⟩

end PaperIIClean.Manuscript.DirectResidual
#print axioms PaperIIClean.Manuscript.DirectResidual.actual_reduced_euler_trace_two
#print axioms PaperIIClean.Manuscript.DirectResidual.actual_residual_polynomial
