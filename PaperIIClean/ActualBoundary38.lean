import PaperIIClean.Correspondence38
import Mathlib.FieldTheory.Galois.Basic

/-! Lemma 4.15: the finite quotient is now connected to the actual
constructed descended period representation, not an independent
abstract sigma. The fixed scalar coordinates theorem uses the
actual finite Galois fixed-field theorem. General semilinear
descent and Fontaine de Rham comparison are not constructed here. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {K G V Q : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [Group Q] [Finite Q]

theorem constructed_period_finite_and_inertia
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hdiff : ∀ h ∈ H, ∀ v, rho h v - v ∈
      Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hker : ∀ g, pi g = 1 → g ∈ H) (I : Subgroup G) :
    (Set.range (descendedPeriodRepresentation rho H chi hnormal)).Finite ∧
      (Set.range (fun i : I =>
        descendedPeriodRepresentation rho H chi hnormal (i : G))).Finite := by
  apply PaperIIClean.Manuscript.FinitePeriod.finite_period_and_inertia_image
    pi (descendedPeriodRepresentation rho H chi hnormal) hp _ I
  intro g hg
  exact descended_period_trivial_on_splitting_subgroup rho H chi hnormal hdiff g (hker g hg)

end
end PaperIIClean.Manuscript.RaynaudPeriod

namespace PaperIIClean.Manuscript.FinitePeriod
noncomputable section
variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L]

/-- Fixed vectors in a split coordinate space with the standard
semilinear Galois action are exactly the base-field coordinates.
This is the untwisted scalar-descent case, not the general
semilinear descent theorem. -/
theorem fixed_coordinates_descend (d : ℕ) (x : Fin d → L) :
    (∀ g : L ≃ₐ[K] L, ∀ i, g (x i) = x i) ↔
      ∃ y : Fin d → K, ∀ i, algebraMap K L (y i) = x i := by
  constructor
  · intro hx
    have h : ∀ i, ∃ y : K, algebraMap K L y = x i := by
      intro i
      exact (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (x i)).mpr
        (fun g => hx g i)
    choose y hy using h
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩ g i
    rw [← hy i, AlgEquiv.commutes]

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.constructed_period_finite_and_inertia
#print axioms PaperIIClean.Manuscript.FinitePeriod.fixed_coordinates_descend
