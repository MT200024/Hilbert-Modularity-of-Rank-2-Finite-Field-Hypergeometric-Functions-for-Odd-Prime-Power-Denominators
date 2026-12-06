import PaperIIClean.LiftingDeductions45
import PaperIIClean.NonGeometricD
import PaperIIClean.OrdinaryPrincipalUnits

/-! #45: put the corrected quotient character into the actual
principal-unit subgroup of the valuation ring, not just state a
pro-p property abstractly. The open congruence filtration and the
finite-order restriction are the ingredients of the cited condition.
#46: deduce every parallel weight from the same weight-zero quotient
and the cyclotomic determinant weight. -/
namespace PaperIIClean.Manuscript.LiftingDeductions
noncomputable section
variable {R G : Type*} [CommRing R] [Group G]

theorem corrected_quotient_into_principal_units
    (I : Ideal R) (p : ℕ) (hp : (p : R) ∈ I)
    (psi lift : G →* Rˣ)
    (hred : ∀ g, Units.map (Ideal.Quotient.mk I).toMonoidHom (psi g) =
      Units.map (Ideal.Quotient.mk I).toMonoidHom (lift g))
    (J : Subgroup G) (hpsi : (Set.range (psi.comp J.subtype)).Finite)
    (hlift : (Set.range lift).Finite) :
    ∃ phi : G →* Module20.principalUnits I,
      (∀ g, (phi g : Rˣ) * lift g = psi g) ∧
      (Set.range (fun j : J => (phi (j : G) : Rˣ))).Finite ∧
      (∀ n, IsPGroup p (Module20.principalUnits I ⧸ Module20.principalLayer I n)) := by
  let c := Module14.removeCharacter psi lift
  have h := Module20.removed_character_inertia
    (Units.map (Ideal.Quotient.mk I).toMonoidHom) psi lift hred J hpsi hlift
  let phi : G →* Module20.principalUnits I :=
    { toFun := fun g => ⟨c g,h.1 g⟩
      map_one' := by apply Subtype.ext; exact map_one c
      map_mul' := by intro g g'; apply Subtype.ext; exact map_mul c g g' }
  refine ⟨phi,?_,?_,fun n => Module20.congruence_quotient_pgroup I p hp n⟩
  · intro g
    change (psi g * (lift g)⁻¹) * lift g = psi g
    rw [mul_assoc,inv_mul_cancel,mul_one]
  · exact h.2

end
end PaperIIClean.Manuscript.LiftingDeductions
#print axioms PaperIIClean.Manuscript.LiftingDeductions.corrected_quotient_into_principal_units
