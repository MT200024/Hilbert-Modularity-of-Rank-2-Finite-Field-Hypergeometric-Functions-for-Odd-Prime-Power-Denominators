import PaperIIClean.TrackCOrdinary39

/-! #39: remove the separate linear section premise from the ordinary
quotient theorem. A rank-one surjective quotient has a section; the
section is only linear, not asserted equivariant. -/
namespace PaperIIClean.Manuscript.LabelledOrdinary
noncomputable section
variable {F E K G V Y Q : Type*} [Field F] [Field E] [Field K]
  [Algebra F E] [Group G] [Group Q] [Finite Q]
  [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]

theorem labelled_DO_from_surjective_finite_period
    (rho : Representation F G V) (rY : Representation F G Y)
    (q : V →ₗ[F] Y) (hqsurj : Function.Surjective q)
    (hq : ∀ g v, q (rho g v) = rY g (q v))
    (hr : Module.finrank F Y = 1)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hk : ∀ g, pi g = 1 → ∀ y, rY g y = y)
    (weights : (G →* Eˣ) → (K →+* E) → ℤ)
    (hHT : ∀ chi : G →* Eˣ, (Set.range chi).Finite →
      ∀ t, weights chi t = 0) :
    LabelledDO (baseChangedRepresentation (E := E) rho) weights := by
  obtain ⟨e⟩ := Module58.period_line_equivalence hr
  obtain ⟨x,hx⟩ := hqsurj (e 1)
  let s : Y →ₗ[F] V :=
    { toFun := fun y => e.symm y • x
      map_add' := by intro y z; rw [map_add,add_smul]
      map_smul' := by
        intro a y
        rw [map_smul,smul_eq_mul,mul_smul]
        rfl }
  have hs : q.comp s = LinearMap.id := by
    ext y
    change q (e.symm y • x) = y
    rw [map_smul,hx,← map_smul,smul_eq_mul,mul_one,e.apply_symm_apply]
  exact labelled_DO_from_finite_period rho rY q s hs hq hr pi hp hk weights hHT
end
end PaperIIClean.Manuscript.LabelledOrdinary
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.labelled_DO_from_surjective_finite_period
