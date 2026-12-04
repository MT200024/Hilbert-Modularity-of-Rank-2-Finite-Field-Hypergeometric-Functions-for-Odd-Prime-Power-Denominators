import PaperIIClean.RaynaudDescent
import PaperIIClean.LocalOrdinaryAlgebra
import Mathlib

/-! #36 and #38: make the finite quotient of the constructed Raynaud
period representation explicit. This is a conditional algebraic
consequence of the actual Tate filtration; no de Rham or automorphy
assertion is smuggled in as a predicate. The precise geometric inputs
and remaining Skinner–Wiles obligations are recorded separately. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {K G Q V : Type*} [Field K] [Group G] [Group Q]
  [AddCommGroup V] [Module K V]

theorem descended_period_factors_through_finite_quotient
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hdiff : ∀ h ∈ H, ∀ v, rho h v - v ∈
      Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hker : ∀ g, pi g = 1 → g ∈ H) :
    ∃ tau : Q →* Module.End K
      (V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi),
      ∀ g, tau (pi g) = descendedPeriodRepresentation rho H chi hnormal g := by
  apply Module13.factor_through_surjection pi (descendedPeriodRepresentation rho H chi hnormal) hp
  intro g hg
  exact descended_period_trivial_on_splitting_subgroup rho H chi hnormal hdiff g (hker g hg)

theorem descended_period_finite_image
    [Finite Q] (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hdiff : ∀ h ∈ H, ∀ v, rho h v - v ∈
      Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hker : ∀ g, pi g = 1 → g ∈ H) :
    (Set.range (descendedPeriodRepresentation rho H chi hnormal)).Finite := by
  exact Module13.finite_image_of_finite_quotient pi (descendedPeriodRepresentation rho H chi hnormal) hp
    (fun g hg => descended_period_trivial_on_splitting_subgroup rho H chi hnormal hdiff g (hker g hg))

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.descended_period_factors_through_finite_quotient
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.descended_period_finite_image
