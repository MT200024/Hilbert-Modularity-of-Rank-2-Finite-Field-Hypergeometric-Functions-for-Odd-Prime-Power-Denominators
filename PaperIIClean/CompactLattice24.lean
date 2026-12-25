import PaperIIClean.NextBoundary24

/-! A compact orbit of finitely many generators is contained in
one member of any increasing open Noetherian lattice exhaustion.
The exhaustion for the manuscript coefficient field must still be
instantiated, together with the geometric representation. -/
namespace PaperIIClean.Manuscript.StableLattice
variable {R E V G : Type*} [CommRing R] [Field E] [Algebra R E]
  [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
  [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace V]

theorem compact_finite_orbits_bound
    (rho : Representation R G V) (S : Finset V)
    (hc : ∀ x : V, Continuous (fun g : G => rho g x))
    (B : ℕ → Submodule R V) (hmono : Monotone B)
    (hopen : ∀ n, IsOpen (B n : Set V))
    (hcover : ∀ x : V, ∃ n, x ∈ B n) :
    ∃ n, ∀ g x, x ∈ S → rho g x ∈ B n := by
  classical
  have h : ∀ x : V, ∃ n, ∀ g, rho g x ∈ B n := by
    intro x
    have hsub : Set.range (fun g : G => rho g x) ⊆ ⋃ n, (B n : Set V) := by
      rintro _ ⟨g,rfl⟩
      obtain ⟨n,hn⟩ := hcover (rho g x)
      exact Set.mem_iUnion.mpr ⟨n,hn⟩
    obtain ⟨n,hn⟩ := (isCompact_range (hc x)).elim_directed_cover
      (fun n => (B n : Set V)) hopen hsub
      (fun i j => ⟨max i j,hmono (le_max_left _ _),hmono (le_max_right _ _)⟩)
    exact ⟨n,fun g => hn ⟨g,rfl⟩⟩
  choose n hn using h
  refine ⟨S.sup n,?_⟩
  intro g x hx
  exact hmono (Finset.le_sup hx) (hn x g)

theorem compact_orbit_lattice_exists
    (rho : Representation R G V) (S : Finset V)
    (hc : ∀ x : V, Continuous (fun g : G => rho g x))
    (B : ℕ → Submodule R V) (hmono : Monotone B)
    (hopen : ∀ n, IsOpen (B n : Set V))
    (hcover : ∀ x : V, ∃ n, x ∈ B n)
    (hNoeth : ∀ n, IsNoetherian R (B n))
    (hspan : Submodule.span E (S : Set V) = ⊤) :
    (orbitSpan rho (S : Set V)).FG ∧
      Submodule.span E (orbitSpan rho (S : Set V) : Set V) = ⊤ ∧
      (∀ g x, x ∈ orbitSpan rho (S : Set V) →
        rho g x ∈ orbitSpan rho (S : Set V)) := by
  obtain ⟨n,hn⟩ := compact_finite_orbits_bound rho S hc B hmono hopen hcover
  letI := hNoeth n
  obtain ⟨hfg,hfull⟩ := bounded_orbit_full_rank rho (S : Set V) (B n) hn hspan
  exact ⟨hfg,hfull,orbitSpan_stable rho (S : Set V)⟩

end PaperIIClean.Manuscript.StableLattice
#print axioms PaperIIClean.Manuscript.StableLattice.compact_finite_orbits_bound
#print axioms PaperIIClean.Manuscript.StableLattice.compact_orbit_lattice_exists
