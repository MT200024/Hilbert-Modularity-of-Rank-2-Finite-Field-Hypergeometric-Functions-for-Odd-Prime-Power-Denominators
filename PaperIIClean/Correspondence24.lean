import PaperIIClean.Focus24ResidualTrace

/-! Manuscript lines 1913--1998: supply actual reductions of the
character sums to the existing dense Frobenius semisimple descent.
The integral geometric lattice, determinant, Chebotarev density and
identification of the cyclotomic sign remain to be instantiated. -/
namespace PaperIIClean.Manuscript.DirectResidual
variable {G R k : Type*} [Group G] [CommRing R] [Field k]
  [TopologicalSpace G] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
variable (p a : ℕ) [Fact (Nat.Prime p)] [CharP k p]

theorem residual_decomposition_from_integral_characters
    (rho : Representation k G (k × k)) (delta : G →* k)
    (hcont : ∀ x : k × k, Continuous (fun g : G => rho g x))
    (hvalues : ∀ g, delta g = 1 ∨ delta g = -1)
    (hd : ∀ g, Module18.coordDet (rho g) = delta g)
    (hss : Module18.InvariantComplements (fun g => rho g))
    (s : G) (hs : delta s = -1) (h2 : (2 : k) ≠ 0)
    (S : Set delta.ker) (hD : Dense (Module19.conjugacySaturation S))
    (F : delta.ker → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (red : R →+* k) (t : ∀ i, F i) (A : ∀ i, F i → R)
    (ht : ∀ i ∈ S, t i ≠ 0) (ht1 : ∀ i ∈ S, t i ≠ 1)
    (hzero : ∀ i ∈ S, A i 0 = 0)
    (hpow : ∀ i ∈ S, ∀ y : F i, y ≠ 0 → A i y ^ (p^a) = 1)
    (hcard : ∀ i ∈ S, p ∣ Fintype.card (F i)-1)
    (htrace : ∀ i ∈ S, Module18.coordTrace (rho (i : G)) =
      Module7.reducedEulerSum (fun y => red (A i y)) (t i)) :
    ∃ e : (k × k) ≃ₗ[k] (k × k), ∀ (g : G) (x : k × k),
      rho g (e x) = e (x.1,delta g*x.2) := by
  apply residual_decomposition_from_euler p a rho delta hcont hvalues hd hss
    s hs h2 S hD F t (fun i y => red (A i y)) ht ht1
  · intro i hi
    rw [hzero i hi, map_zero]
  · intro i hi y hy
    rw [← map_pow, hpow i hi y hy, map_one]
  · exact hcard
  · exact htrace

end PaperIIClean.Manuscript.DirectResidual
#print axioms PaperIIClean.Manuscript.DirectResidual.residual_decomposition_from_integral_characters
