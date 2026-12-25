import PaperIIClean.Correspondence24
import Mathlib.RingTheory.Noetherian.Basic

/-! Integral stable lattice construction from a bounded orbit:
the orbit span is an actual R-submodule, invariant under the group,
and finitely generated inside a Noetherian bounding submodule.
The compactness-to-boundedness step for the actual p-adic
representation and identification with geometric W^B remain open. -/
namespace PaperIIClean.Manuscript.StableLattice
variable {R V G : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Group G]

def orbitSpan (rho : Representation R G V) (S : Set V) : Submodule R V :=
  Submodule.span R {v | ∃ g : G, ∃ x ∈ S, rho g x = v}

theorem generators_mem_orbitSpan (rho : Representation R G V)
    (S : Set V) (x : V) (hx : x ∈ S) : x ∈ orbitSpan rho S := by
  apply Submodule.subset_span
  exact ⟨1, x, hx, by rw [map_one]; rfl⟩

theorem orbitSpan_stable (rho : Representation R G V) (S : Set V)
    (g : G) (x : V) (hx : x ∈ orbitSpan rho S) :
    rho g x ∈ orbitSpan rho S := by
  have hle : orbitSpan rho S ≤ (orbitSpan rho S).comap (rho g) := by
    apply Submodule.span_le.mpr
    rintro y ⟨h, z, hz, rfl⟩
    change rho g (rho h z) ∈ orbitSpan rho S
    apply Submodule.subset_span
    refine ⟨g*h, z, hz, ?_⟩
    rw [map_mul]
    rfl
  exact hle hx

theorem orbitSpan_le_bound (rho : Representation R G V) (S : Set V)
    (B : Submodule R V) (hb : ∀ g x, x ∈ S → rho g x ∈ B) :
    orbitSpan rho S ≤ B := by
  apply Submodule.span_le.mpr
  rintro y ⟨g, x, hx, rfl⟩
  exact hb g x hx

/-- Boundedness suffices for finite generation even if the ambient
R-module is not Noetherian (as for a p-adic vector space over its
valuation ring). Apply this to the containing finitely generated
valuation-ring lattice. -/
theorem orbitSpan_finitely_generated (rho : Representation R G V)
    (S : Set V) (B : Submodule R V) [IsNoetherian R B]
    (hb : ∀ g x, x ∈ S → rho g x ∈ B) :
    (orbitSpan rho S).FG := by
  let C : Submodule R B := (orbitSpan rho S).comap B.subtype
  have hC : C.FG := IsNoetherian.noetherian C
  have hmap : C.map B.subtype = orbitSpan rho S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, orbitSpan_le_bound rho S B hb hx⟩, hx, rfl⟩
  rw [← hmap]
  exact hC.map B.subtype

end PaperIIClean.Manuscript.StableLattice
#print axioms PaperIIClean.Manuscript.StableLattice.orbitSpan
#print axioms PaperIIClean.Manuscript.StableLattice.generators_mem_orbitSpan
#print axioms PaperIIClean.Manuscript.StableLattice.orbitSpan_stable
#print axioms PaperIIClean.Manuscript.StableLattice.orbitSpan_finitely_generated
