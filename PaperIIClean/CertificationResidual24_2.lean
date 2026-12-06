import PaperIIClean.NonGeometricB
import PaperIIClean.ResidualFrobeniusDensity

/-! #24/#2: use a ring-valued integral Euler sum before reduction,
and obtain the decomposition for every supplied descent of either
twist class. Density and actual reduction/semisimplification
correspondence are explicit inputs, not conclusions assumed. -/
namespace PaperIIClean.Manuscript.DirectResidual
open scoped BigOperators
noncomputable section
variable {G k R : Type*} [Group G] [Field k] [CommRing R] [TopologicalSpace G]
  [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
variable (p a : ℕ) [Fact (Nat.Prime p)] [CharP k p]

theorem residual_from_integral_euler_all_descents
    (red : R →+* k)
    (rho : Representation k G (k × k)) (delta : G →* k)
    (hcont : ∀ x : k × k, Continuous (fun g : G => rho g x))
    (hvalues : ∀ g, delta g = 1 ∨ delta g = -1)
    (hd : ∀ g, Module18.coordDet (rho g) = delta g)
    (hss : Module18.InvariantComplements (fun g => rho g))
    (s : G) (hs : delta s = -1) (h2 : (2 : k) ≠ 0)
    (S : Set delta.ker) (hD : Dense (Module19.conjugacySaturation S))
    (F : delta.ker → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (t : ∀ i, F i) (A : ∀ i, F i → R)
    (ht : ∀ i ∈ S, t i ≠ 0) (ht1 : ∀ i ∈ S, t i ≠ 1)
    (hzero : ∀ i ∈ S, A i 0 = 0)
    (hpow : ∀ i ∈ S, ∀ y : F i, y ≠ 0 → A i y ^ (p^a) = 1)
    (hcard : ∀ i ∈ S, p ∣ Fintype.card (F i)-1)
    (htrace : ∀ i ∈ S, Module18.coordTrace (rho (i : G)) =
      red (-(∑ x ∈ (Module7.affineDomain : Finset (F i)), A i (Module7.eulerR (t i) x))))
    (D : Type*) (tau : D → Representation k G (k × k))
    (hclass : ∀ d, (∀ g x, tau d g x = rho g x) ∨
      (∀ g x, tau d g x = delta g • rho g x)) :
    (∃ e : (k × k) ≃ₗ[k] (k × k), ∀ g x,
      rho g (e x) = e (x.1,delta g*x.2)) ∧
    (∀ d, ∃ e : (k × k) ≃ₗ[k] (k × k), ∀ g x,
      tau d g (e x) = e (x.1,delta g*x.2)) := by
  let B : ∀ i, F i → k := fun i y => red (A i y)
  have hB0 : ∀ i ∈ S, B i 0 = 0 := by
    intro i hi
    simp [B,hzero i hi]
  have hBp : ∀ i ∈ S, ∀ y : F i, y ≠ 0 → B i y ^ (p^a) = 1 := by
    intro i hi y hy
    change red (A i y) ^ (p^a) = 1
    rw [← map_pow,hpow i hi y hy,map_one]
  have htr : ∀ i ∈ S, Module18.coordTrace (rho (i : G)) =
      Module7.reducedEulerSum (B i) (t i) := by
    intro i hi
    rw [htrace i hi]
    simp [Module7.reducedEulerSum,B,map_sum]
  obtain ⟨e,he⟩ := residual_decomposition_from_euler p a rho delta hcont hvalues hd
    hss s hs h2 S hD F t B ht ht1 hB0 hBp hcard htr
  refine ⟨⟨e,he⟩,?_⟩
  intro d
  rcases hclass d with h | h
  · exact ⟨e,fun g x => (h g (e x)).trans (he g x)⟩
  · exact PaperIIClean.Manuscript.IntroResidual.quadratic_twist_residual_equivalence
      rho (tau d) delta hvalues e he h

end
end PaperIIClean.Manuscript.DirectResidual
#print axioms PaperIIClean.Manuscript.DirectResidual.residual_from_integral_euler_all_descents
