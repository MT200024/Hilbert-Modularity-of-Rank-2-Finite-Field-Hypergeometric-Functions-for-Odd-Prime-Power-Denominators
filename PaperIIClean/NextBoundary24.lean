import PaperIIClean.ActualBoundary24
import Mathlib.Topology.MetricSpace.Bounded

/-! Compactness yields genuine metric boundedness of every continuous
orbit. The field-span condition proves full rank of the orbit span.
The remaining arithmetic step is to put bounded p-adic orbits inside a
common finitely generated valuation-ring lattice and to identify the
geometric representation and its residual trace. -/
namespace PaperIIClean.Manuscript.StableLattice

section CompactOrbit
variable {G V : Type*} [TopologicalSpace G] [CompactSpace G]
  [PseudoMetricSpace V]

theorem continuous_orbit_bounded (f : G → V) (hf : Continuous f) :
    Bornology.IsBounded (Set.range f) := by
  exact (isCompact_range hf).isBounded

theorem continuous_orbit_closedBall (f : G → V) (hf : Continuous f) (c : V) :
    ∃ R : ℝ, ∀ g, dist (f g) c ≤ R := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall c).mp
    (continuous_orbit_bounded f hf)
  exact ⟨R,fun g => hR ⟨g,rfl⟩⟩

end CompactOrbit

section FullSpan
variable {R E V G : Type*} [CommRing R] [Field E] [Algebra R E]
  [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V] [Group G]

theorem orbitSpan_full_field_span (rho : Representation R G V) (S : Set V)
    (hS : Submodule.span E S = ⊤) :
    Submodule.span E (orbitSpan rho S : Set V) = ⊤ := by
  apply top_unique
  rw [← hS]
  exact Submodule.span_mono (fun x hx => generators_mem_orbitSpan rho S x hx)

theorem bounded_orbit_full_rank (rho : Representation R G V)
    (S : Set V) (B : Submodule R V) [IsNoetherian R B]
    (hb : ∀ g x, x ∈ S → rho g x ∈ B)
    (hS : Submodule.span E S = ⊤) :
    (orbitSpan rho S).FG ∧ Submodule.span E (orbitSpan rho S : Set V) = ⊤ :=
  ⟨orbitSpan_finitely_generated rho S B hb, orbitSpan_full_field_span rho S hS⟩

end FullSpan
end PaperIIClean.Manuscript.StableLattice
#print axioms PaperIIClean.Manuscript.StableLattice.continuous_orbit_bounded
#print axioms PaperIIClean.Manuscript.StableLattice.continuous_orbit_closedBall
#print axioms PaperIIClean.Manuscript.StableLattice.orbitSpan_full_field_span
#print axioms PaperIIClean.Manuscript.StableLattice.bounded_orbit_full_rank
