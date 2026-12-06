import PaperIIClean.FinalOrdinary39
import PaperIIClean.ActualBoundary38

/-! #39: use the canonical quotient map of the same descended
cyclotomic eigenspace, not an independently supplied period map.
Rank one and the labelled HT comparison must still be instantiated
from the actual #36--38. -/
namespace PaperIIClean.Manuscript.LabelledOrdinary
open PaperIIClean.Manuscript.RaynaudPeriod
open scoped TensorProduct
noncomputable section
variable {F E K G V Q : Type*} [Field F] [Field E] [Field K]
  [Algebra F E] [Group G] [Group Q] [Finite Q]
  [AddCommGroup V] [Module F V]

theorem ordinary_from_canonical_descended_quotient
    (rho : Representation F G V) (H : Subgroup G) (chi : G →* F)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hdiff : ∀ h ∈ H, ∀ v, rho h v - v ∈
      Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
    (hr : Module.finrank F (V ⧸
      Module13.characterSubspace (fun g => rho g) (H : Set G) chi) = 1)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hker : ∀ g, pi g = 1 → g ∈ H)
    (weights : (G →* Eˣ) → (K →+* E) → ℤ)
    (hHT : ∀ c : G →* Eˣ, (Set.range c).Finite →
      ∀ t, weights c t = 0) :
    LabelledDO (baseChangedRepresentation (E := E) rho) weights := by
  let S := Module13.characterSubspace (fun g => rho g) (H : Set G) chi
  let rY := descendedPeriodRepresentation rho H chi hnormal
  have heq : ∀ g v, S.mkQ (rho g v) = rY g (S.mkQ v) := by
    intro g v
    rfl
  have hk : ∀ g, pi g = 1 → ∀ y : V ⧸ S, rY g y = y := by
    intro g hg y
    have h := descended_period_trivial_on_splitting_subgroup
      rho H chi hnormal hdiff g (hker g hg)
    change descendedPeriodRepresentation rho H chi hnormal g y = y
    rw [h]
    rfl
  exact labelled_DO_from_surjective_finite_period rho rY S.mkQ
    S.mkQ_surjective heq hr pi hp hk weights hHT

end
end PaperIIClean.Manuscript.LabelledOrdinary
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.ordinary_from_canonical_descended_quotient
