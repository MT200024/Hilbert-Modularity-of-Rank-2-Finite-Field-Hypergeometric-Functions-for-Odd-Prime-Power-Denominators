import PaperIIClean.ActualSkinnerWilesApplication

/-! #45–46. Use one inertia character for the principal-unit correction
and for the weight-zero quotient. The labelled weight comparison and
the automorphic weight convention remain explicit local inputs. -/
namespace PaperIIClean.Manuscript.LiftingDeductions
variable {R G Λ : Type*} [CommRing R] [Group G]

theorem corrected_quotient_and_parallel_weight
    (I : Ideal R) (p : ℕ) (hp : (p : R) ∈ I)
    (psi lift : G →* Rˣ)
    (hred : ∀ g, Units.map (Ideal.Quotient.mk I).toMonoidHom (psi g) =
      Units.map (Ideal.Quotient.mk I).toMonoidHom (lift g))
    (J : Subgroup G) (hpsi : (Set.range (psi.comp J.subtype)).Finite)
    (hlift : (Set.range lift).Finite)
    (w : (G →* Rˣ) → Λ → ℤ)
    (hHT : ∀ chi : G →* Rˣ, (Set.range (chi.comp J.subtype)).Finite →
      ∀ i, w chi i = 0)
    (a k : Λ → ℤ) (hdet : ∀ i, a i + w psi i = -1)
    (hwt : ∀ i, max (a i) (w psi i) - min (a i) (w psi i) = k i - 1) :
    ∃ phi : G →* Module20.principalUnits I,
      (∀ g, (phi g : Rˣ) * lift g = psi g) ∧
      (∀ other : G →* Module20.principalUnits I,
        (∀ g, (other g : Rˣ) * lift g = psi g) → other = phi) ∧
      (Set.range (fun j : J => (phi (j : G) : Rˣ))).Finite ∧
      (∀ n, IsPGroup p (Module20.principalUnits I ⧸ Module20.principalLayer I n)) ∧
      (∀ i, a i = -1) ∧ (∀ i, k i = 2) := by
  obtain ⟨phi,he,hfin,hp'⟩ :=
    corrected_quotient_into_principal_units I p hp psi lift hred J hpsi hlift
  refine ⟨phi,he,?_,hfin,hp',labelled_parallel_weight_two_from_ordinary a (w psi) k
    (hHT psi hpsi) hdet hwt⟩
  intro other ho
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  exact mul_right_cancel ((ho g).trans (he g).symm)

end PaperIIClean.Manuscript.LiftingDeductions
