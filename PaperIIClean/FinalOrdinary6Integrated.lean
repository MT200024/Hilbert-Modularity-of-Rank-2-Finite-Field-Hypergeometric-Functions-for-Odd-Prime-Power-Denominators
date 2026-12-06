import PaperIIClean.FinalOrdinary6
import PaperIIClean.RaynaudDescent
import PaperIIClean.RealCyclotomicDegree

/-! Definition #6: an arbitrary rank-one quotient, not a chosen
coordinate copy of the coefficient field. The weight assignment
is explicitly a rank-one character weight datum, not Fontaine theory. -/
namespace PaperIIClean.Manuscript.LabelledOrdinary
noncomputable section
variable {E K G V : Type*} [Field E] [Field K] [Group G]
  [AddCommGroup V] [Module E V]

theorem ordinary_of_rank_one_quotient
    {Y : Type*} [AddCommGroup Y] [Module E Y]
    (rho : Representation E G V) (rY : Representation E G Y)
    (q : V →ₗ[E] Y) (hq : Function.Surjective q)
    (heq : ∀ g v, q (rho g v) = rY g (q v))
    (e : E ≃ₗ[E] Y) (chi : G →* Eˣ)
    (hchi : ∀ g y, rY g y = (chi g : E) • y)
    (weights : (G →* Eˣ) → (K →+* E) → ℤ)
    (hw : ∀ t, weights chi t = 0) :
    PaperIIClean.Manuscript.Batch9.Ordinary rho weights :=
  PaperIIClean.Manuscript.Batch9.ordinary_from_period_line
    rho rY q hq heq e chi hchi weights hw

/-- Transport the quotient character canonically through a basis of
the one-dimensional space; its action, not a chosen scalar, determines it. -/
theorem rank_one_quotient_character
    {Y : Type*} [AddCommGroup Y] [Module E Y]
    (rY : Representation E G Y) (hr : Module.finrank E Y = 1) :
    ∃ chi : G →* Eˣ, ∀ g y, rY g y = (chi g : E) • y := by
  obtain ⟨e⟩ := Module58.period_line_equivalence hr
  have hone : ∀ y : Y, rY 1 y = y := by intro y; rw [map_one]; rfl
  have hmul : ∀ g h : G, ∀ y : Y, rY (g*h) y = rY g (rY h y) := by
    intro g h y
    rw [map_mul]
    rfl
  exact ⟨Module60.rankOneUnitCharacter e (fun g => rY g) hone hmul,
    Module60.unitCharacter_action e (fun g => rY g) hone hmul⟩

/-- The numerator label picks another generator of the actual real
cyclotomic subfield; it is not the Hodge--Tate embedding label. -/
theorem ordinary_label_field (N : ℕ) [NeZero N]
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L]
    (m : ℕ) (hm : m.Coprime N) :
    IntermediateField.adjoin ℚ
        ({(IsCyclotomicExtension.zeta N ℚ L) ^ m +
          ((IsCyclotomicExtension.zeta N ℚ L) ^ m)⁻¹} : Set L) =
        Module44.realCyclotomicField N L := by
  simpa only [Module44.realCyclotomicField] using
    (Module4.canonical_primitive_label_fixedField N L m hm)

end
end PaperIIClean.Manuscript.LabelledOrdinary
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.ordinary_of_rank_one_quotient
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.rank_one_quotient_character
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.ordinary_label_field
