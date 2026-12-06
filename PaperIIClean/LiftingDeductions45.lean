import PaperIIClean.Batch9Candidates
import PaperIIClean.OrdinaryPrincipalUnits

/-! The local diagonal-character correction and weight-two/twist
deductions. No Skinner--Wiles theorem, Hilbert form, or automorphic
existence is postulated as a Lean axiom. -/
namespace PaperIIClean.Manuscript.LiftingDeductions
noncomputable section
variable {E G I : Type*} [Field E] [Group G]

theorem corrected_ordinary_characters
    (psi1 psi2 lift1 lift2 : G →* Eˣ)
    (eps : G →* Eˣ) (hdet : ∀ g, psi1 g * psi2 g = eps g) :
    ∃ phi1 phi2 : G →* Eˣ,
      (∀ g, phi1 g * lift1 g = psi1 g) ∧
      (∀ g, phi2 g * lift2 g = psi2 g) ∧
      (∀ g, (phi1 g * lift1 g) * (phi2 g * lift2 g) = eps g) := by
  let phi1 := PaperIIClean.Module14.removeCharacter psi1 lift1
  let phi2 := PaperIIClean.Module14.removeCharacter psi2 lift2
  have h1 : ∀ g, phi1 g * lift1 g = psi1 g := by
    intro g
    change (psi1 g * (lift1 g)⁻¹) * lift1 g = psi1 g
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have h2 : ∀ g, phi2 g * lift2 g = psi2 g := by
    intro g
    change (psi2 g * (lift2 g)⁻¹) * lift2 g = psi2 g
    rw [mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨phi1, phi2, h1, h2, fun g => by rw [h1, h2, hdet]⟩

theorem labelled_parallel_weight_two_from_ordinary
    (a b k : I → ℤ) (hb : ∀ i, b i = 0)
    (hs : ∀ i, a i+b i = -1)
    (hk : ∀ i, max (a i) (b i)-min (a i) (b i) = k i-1) :
    (∀ i, a i = -1) ∧ (∀ i, k i = 2) := by
  have ha : ∀ i, a i = -1 := by intro i; have h := hs i; rw [hb i] at h; omega
  refine ⟨ha, ?_⟩
  intro i
  have h := hk i
  rw [ha i, hb i] at h
  norm_num at h
  omega

open PaperIIClean.Manuscript.AutomorphicTwist

theorem quadratic_twist_intertwiner
    (rho tau : G →* Matrix (Fin 2) (Fin 2) E)
    (chi : G →* Eˣ) (C : Matrix (Fin 2) (Fin 2) E)
    (h : ∀ g, rho g * C = C * tau g) :
    ∀ g, twist rho chi g * C = C * twist tau chi g := by
  intro g
  change ((chi g : E) • rho g) * C = C * ((chi g : E) • tau g)
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

end
end PaperIIClean.Manuscript.LiftingDeductions
#print axioms PaperIIClean.Manuscript.LiftingDeductions.corrected_ordinary_characters
#print axioms PaperIIClean.Manuscript.LiftingDeductions.labelled_parallel_weight_two_from_ordinary
#print axioms PaperIIClean.Manuscript.LiftingDeductions.quadratic_twist_intertwiner
