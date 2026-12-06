import PaperIIClean.LabelledOrdinary6
import PaperIIClean.RaynaudDescent

/-! Track C: construct the ordinary character on the scalar-extended
period line itself; the finite-image HT comparison is an explicit
published-theorem input. No assertion of geometric toricity here. -/
namespace PaperIIClean.Manuscript.LabelledOrdinary
open scoped TensorProduct
noncomputable section
variable {F E K G V Y Q : Type*} [Field F] [Field E] [Field K]
  [Algebra F E] [Group G] [Group Q] [Finite Q]
  [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]

theorem baseChanged_trivial_on_kernel
    (rY : Representation F G Y) (pi : G →* Q)
    (hk : ∀ g, pi g = 1 → ∀ y, rY g y = y) (g : G) (hg : pi g = 1) :
    ∀ y : E ⊗[F] Y, baseChangedRepresentation (E := E) rY g y = y := by
  have h : rY g = LinearMap.id := LinearMap.ext (hk g hg)
  intro y
  change (rY g).baseChange E y = y
  rw [h, LinearMap.baseChange_id]
  rfl

theorem labelled_DO_from_finite_period
    (rho : Representation F G V) (rY : Representation F G Y)
    (q : V →ₗ[F] Y) (s : Y →ₗ[F] V) (hs : q.comp s = LinearMap.id)
    (hq : ∀ g v, q (rho g v) = rY g (q v))
    (hr : Module.finrank F Y = 1)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hk : ∀ g, pi g = 1 → ∀ y, rY g y = y)
    (weights : (G →* Eˣ) → (K →+* E) → ℤ)
    (hHT : ∀ chi : G →* Eˣ, (Set.range chi).Finite →
      ∀ t, weights chi t = 0) :
    LabelledDO (baseChangedRepresentation (E := E) rho) weights := by
  let R := baseChangedRepresentation (E := E) rY
  have hdim : Module.finrank E (E ⊗[F] Y) = 1 := by
    rw [Module.finrank_baseChange, hr]
  obtain ⟨e⟩ := Module58.period_line_equivalence hdim
  have hone : ∀ y : E ⊗[F] Y, R 1 y = y := by
    intro y
    rw [map_one]
    rfl
  have hmul : ∀ g h : G, ∀ y : E ⊗[F] Y, R (g*h) y = R g (R h y) := by
    intro g h y
    rw [map_mul]
    rfl
  let chi := Module60.rankOneUnitCharacter e (fun g => R g) hone hmul
  have hfin : (Set.range chi).Finite :=
    Module59.period_character_finite e (fun g => R g) hone hmul pi hp
      (baseChanged_trivial_on_kernel rY pi hk)
  change PaperIIClean.Manuscript.Batch9.Ordinary
    (baseChangedRepresentation (E := E) rho) weights
  exact PaperIIClean.Manuscript.Batch9.ordinary_from_period_line
    (baseChangedRepresentation (E := E) rho) R (q.baseChange E)
    (baseChanged_quotient_split (E := E) q s hs).2
    (baseChanged_quotient_equivariant rho rY q hq) e chi
    (Module60.unitCharacter_action e (fun g => R g) hone hmul)
    weights (hHT chi hfin)

end
end PaperIIClean.Manuscript.LabelledOrdinary
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.baseChanged_trivial_on_kernel
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.labelled_DO_from_finite_period
