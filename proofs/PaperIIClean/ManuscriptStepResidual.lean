import PaperIIClean.CertificationResidual24_2

/-! A nontrivial quadratic determinant supplies a negative element
and excludes characteristic two. No element has to be chosen in advance. -/
namespace PaperIIClean.Manuscript.DirectResidual
open scoped BigOperators
noncomputable section
variable {G k R : Type*} [Group G] [Field k] [CommRing R] [TopologicalSpace G]
  [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
variable (p a : ℕ) [Fact (Nat.Prime p)] [CharP k p]

theorem residual_from_nontrivial_quadratic_determinant
    (red : R →+* k)
    (rho : Representation k G (k × k)) (delta : G →* k)
    (hcont : ∀ x : k × k, Continuous (fun g : G => rho g x))
    (hquad : ∀ g, delta g ^ 2 = 1) (hnt : delta ≠ 1)
    (hd : ∀ g, Module18.coordDet (rho g) = delta g)
    (hss : Module18.InvariantComplements (fun g => rho g))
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
  have hvalues : ∀ g, delta g = 1 ∨ delta g = -1 := by
    intro g
    have he : (delta g - 1) * (delta g + 1) = 0 := by
      rw [show (delta g - 1) * (delta g + 1) = delta g ^ 2 - 1 by ring, hquad, sub_self]
    rcases mul_eq_zero.mp he with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hex : ∃ g, delta g ≠ 1 := by
    by_contra h
    apply hnt
    apply MonoidHom.ext
    intro g
    by_contra hne
    exact h ⟨g,hne⟩
  obtain ⟨s,hs⟩ := hex
  have hm := (hvalues s).resolve_left hs
  have htwo : (2 : k) ≠ 0 := by
    intro h
    have he : (1 : k) = -1 := eq_neg_of_add_eq_zero_left (by rw [one_add_one_eq_two, h])
    exact hs (hm.trans he.symm)
  exact residual_from_integral_euler_all_descents p a red rho delta hcont hvalues hd
    hss s hm htwo S hD F t A ht ht1 hzero hpow hcard htrace D tau hclass

end
end PaperIIClean.Manuscript.DirectResidual
