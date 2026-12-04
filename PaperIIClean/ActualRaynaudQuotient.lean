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


/-! Focused manuscript #36, lem:Raynaud-descent, lines 2667--2700.
The exact split Raynaud period map supplies its kernel character
and the trivial action on the period lattice. The ambient quotient
action and stability are derived, not assumed. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {K G Q V W : Type*} [Field K] [Group G] [Group Q]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The difference under the splitting subgroup lands in the
character subspace, as a consequence of the actual period map. -/
theorem period_difference_mem_characterSubspace
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (q : V →ₗ[K] W)
    (hker : ∀ v, q v = 0 → ∀ h ∈ H, rho h v = chi h • v)
    (hquot : ∀ h ∈ H, ∀ v, q (rho h v) = q v)
    (h : G) (hh : h ∈ H) (v : V) :
    rho h v - v ∈ Module13.characterSubspace (fun g => rho g) (H : Set G) chi := by
  change ∀ g ∈ H, rho g (rho h v - v) = chi g • (rho h v - v)
  apply hker
  rw [map_sub, hquot h hh v, sub_self]

/-- The exact Raynaud map identifies the toric subspace intrinsically.
Every ambient Galois operator and every commuting algebraic
endomorphism preserves the kernel, and the constructed quotient
representation factors through the specified finite Galois quotient.
No ambient action on the period space is assumed. -/
theorem raynaud_descent_from_exact_period_map
    [Finite Q] (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (q : V →ₗ[K] W) (hq : Function.Surjective q)
    (hker : ∀ v, q v = 0 → ∀ h ∈ H, rho h v = chi h • v)
    (hquot : ∀ h ∈ H, ∀ v, q (rho h v) = q v)
    (hnt : ∃ h ∈ H, chi h ≠ 1)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hpi : ∀ g, pi g = 1 → g ∈ H) :
    q.ker = Module13.characterSubspace (fun g => rho g) (H : Set G) chi ∧
    (∀ g v, v ∈ q.ker → rho g v ∈ q.ker) ∧
    (∀ (f : V →ₗ[K] V), (∀ g v, rho g (f v) = f (rho g v)) →
      ∀ v, v ∈ q.ker → f v ∈ q.ker) ∧
    Nonempty ((V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
      ≃ₗ[K] W) ∧
    (∀ h ∈ H, descendedPeriodRepresentation rho H chi hnormal h = 1) ∧
    (∃ tau : Q →* Module.End K
      (V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi),
      ∀ g, tau (pi g) = descendedPeriodRepresentation rho H chi hnormal g) ∧
    (Set.range (descendedPeriodRepresentation rho H chi hnormal)).Finite := by
  have he := Module13.kernel_eq_characterSubspace (fun g => rho g)
    (H : Set G) chi q hker hquot hnt
  have hm : ∀ g h v, rho (g*h) v = rho g (rho h v) := by
    intro g h v
    rw [map_mul]
    rfl
  have hd := period_difference_mem_characterSubspace rho H chi q hker hquot
  refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g v hv
    rw [he] at hv ⊢
    exact Module13.normal_characterSubspace_stable (fun g => rho g) H chi hm hnormal g v hv
  · intro f hf v hv
    rw [he] at hv ⊢
    exact Module13.commuting_preserves_characterSubspace
      (fun g => rho g) (H : Set G) chi f (fun h _ v => hf h v) v hv
  · exact actual_period_quotient_equivalence (fun g => rho g) H chi q hq hker hquot hnt
  · intro h hh
    exact descended_period_trivial_on_splitting_subgroup rho H chi hnormal hd h hh
  · exact descended_period_factors_through_finite_quotient rho H chi hnormal hd pi hp hpi
  · exact descended_period_finite_image rho H chi hnormal hd pi hp hpi

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.period_difference_mem_characterSubspace
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.raynaud_descent_from_exact_period_map
