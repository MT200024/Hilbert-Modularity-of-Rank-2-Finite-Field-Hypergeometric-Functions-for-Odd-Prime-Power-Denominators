import PaperIIClean.OrdinaryPrincipalUnits
import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Teichmüller lifts and ordinary character removal

Paper II, `lem:pro-p-removal`. The lift is constructed on the actual
residue field of an adically complete local ring via Mathlib's perfection.
Completeness and finite residue field are typeclass hypotheses; identifying
the ring of integers of the specific local coefficient field remains open.
-/

namespace PaperIIClean.Module21

open IsLocalRing

noncomputable section

local instance residueFieldStructure (R : Type*) [CommRing R] [IsLocalRing R] :
    Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _

section Residue

variable (R : Type*) [CommRing R] [IsLocalRing R]
local notation "κ" => (R ⧸ maximalIdeal R)
local notation "𝔪" => maximalIdeal R

/-- Reduction of units to the units of the actual residue field. -/
def residueUnits : Rˣ →* κˣ :=
  Units.map (Ideal.Quotient.mk 𝔪).toMonoidHom

/-- The kernel of reduction is the principal-unit subgroup of Module 20. -/
theorem residue_kernel : (residueUnits R).ker = Module20.principalUnits 𝔪 := rfl

/-- The exponent of the multiplicative residue group is prime to the
residue characteristic, expressed as a nonzero cast. -/
theorem residue_exponent_ne_zero [Fintype κ] :
    ((Fintype.card κ - 1 : ℕ) : κ) ≠ 0 := by
  have h : 1 ≤ Fintype.card κ := Fintype.card_pos
  rw [Nat.cast_sub h, FiniteField.cast_card_eq_zero, Nat.cast_one]
  simp

/-- Every residue-field unit satisfies the canonical root equation. -/
theorem residue_unit_pow [Fintype κ] (u : κˣ) :
    u ^ (Fintype.card κ - 1) = 1 := by
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
    (FiniteField.pow_card_sub_one_eq_one (u : κ) (Units.ne_zero u))

/-- Two roots of unity of order dividing n, with n invertible in the
residue field, coincide if their reductions coincide. -/
theorem unit_root_unique [IsDomain R] (u v : Rˣ) (n : ℕ)
    (hn : (n : κ) ≠ 0) (hu : u^n = 1) (hv : v^n = 1)
    (hred : residueUnits R u = residueUnits R v) : u = v := by
  have hp : (u*v⁻¹)^n = 1 := by
    rw [mul_pow, inv_pow, hu, hv, inv_one, mul_one]
  have hr : residueUnits R (u*v⁻¹) = 1 := by
    rw [map_mul, map_inv, hred, mul_inv_cancel]
  have hval : ((u*v⁻¹ : Rˣ) : R) = 1 := by
    apply Module16.reduction_detects_identity (Ideal.Quotient.mk 𝔪) _ n
    · simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun x : Rˣ => (x : R)) hp
    · exact hn
    · exact congrArg (fun x : κˣ => (x : κ)) hr
  have he : u*v⁻¹ = 1 := Units.ext hval
  calc
    u = (u*v⁻¹)*v := by group
    _ = v := by rw [he, one_mul]

end Residue

section Lift

variable {R : Type*} [CommRing R] [IsLocalRing R]
variable (p : ℕ) [Fact (Nat.Prime p)]
variable [CharP (R ⧸ maximalIdeal R) p]
variable [IsAdicComplete (maximalIdeal R) R]
variable [Fintype (R ⧸ maximalIdeal R)]
local notation "κ" => (R ⧸ maximalIdeal R)
local notation "𝔪" => maximalIdeal R

/-- The canonical multiplicative section, using the inverse Frobenius
sequence of the finite residue field. -/
noncomputable def teichRing : κ →* R :=
  (Perfection.teichmuller p 𝔪).comp
    (Perfection.liftMonoidHom p κ κ (MonoidHom.id κ))

/-- The section is a right inverse of residue. -/
theorem teich_ring_reduction (x : κ) : Ideal.Quotient.mk 𝔪 (teichRing (R := R) p x) = x := by
  change Ideal.Quotient.mk 𝔪
    (Perfection.teichmuller p 𝔪 (Perfection.liftMonoidHom p κ κ (MonoidHom.id κ) x)) = x
  calc
    _ = Perfection.coeff κ p 0
        (Perfection.liftMonoidHom p κ κ (MonoidHom.id κ) x) :=
      Perfection.mk_teichmuller _
    _ = x := Perfection.coeffMonoidHom_zero_liftMonoidHom p (MonoidHom.id κ) x

/-- Reduction on units has a canonical multiplicative section. -/
noncomputable def teichUnits : κˣ →* Rˣ := Units.map (teichRing (R := R) p)

/-- The section lifts the prescribed residue unit. -/
theorem teich_unit_reduction (x : κˣ) : residueUnits R (teichUnits (R := R) p x) = x := by
  apply Units.ext
  change Ideal.Quotient.mk 𝔪 (teichRing (R := R) p (x : κ)) = (x : κ)
  exact teich_ring_reduction p _

/-- In particular, the lift is injective. -/
theorem teich_units_injective : Function.Injective (teichUnits (R := R) p) := by
  intro x y h
  exact (teich_unit_reduction p x).symm.trans
    ((congrArg (residueUnits R) h).trans (teich_unit_reduction p y))

/-- The lifted unit is a root of unity of order dividing q-1. -/
theorem teich_unit_pow (x : κˣ) :
    teichUnits (R := R) p x ^ (Fintype.card κ - 1) = 1 := by
  rw [← map_pow, residue_unit_pow R x, map_one]
include p in
/-- Existence and uniqueness of the canonical root lifting a residue unit. -/
theorem teich_unit_exists_unique [IsDomain R] (x : κˣ) :
    ∃! u : Rˣ, residueUnits R u = x ∧ u^(Fintype.card κ-1) = 1 := by
  refine ⟨teichUnits (R := R) p x, ⟨teich_unit_reduction p x, teich_unit_pow p x⟩, ?_⟩
  intro u hu
  exact unit_root_unique R u (teichUnits (R := R) p x) _ (residue_exponent_ne_zero R)
    hu.2 (teich_unit_pow p x) (hu.1.trans (teich_unit_reduction p x).symm)

variable {G : Type*} [Group G]

/-- A residual character has a multiplicative Teichmüller lift. -/
noncomputable def teichCharacter (chi : G →* κˣ) : G →* Rˣ :=
  (teichUnits (R := R) p).comp chi

/-- The character lift has exactly the required reduction. -/
theorem teich_character_reduction (chi : G →* κˣ) (g : G) :
    residueUnits R (teichCharacter (R := R) p chi g) = chi g :=
  teich_unit_reduction p (chi g)

/-- The lift has finite image, without imposing any finiteness on G. -/
theorem teich_character_finite (chi : G →* κˣ) :
    (Set.range (teichCharacter (R := R) p chi)).Finite := by
  let : Finite κˣ := Finite.of_injective (fun u : κˣ => (u : κ)) Units.val_injective
  apply (Set.finite_range (teichUnits (R := R) p)).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨chi g, rfl⟩

/-- Removing the canonical lift gives a character in the principal-unit
subgroup, rather than just a pointwise congruence. -/
noncomputable def removedToPrincipal (psi : G →* Rˣ) : G →* Module20.principalUnits 𝔪 where
  toFun g := ⟨Module14.removeCharacter psi (teichCharacter (R := R) p ((residueUnits R).comp psi)) g, by
    change residueUnits R (Module14.removeCharacter psi
      (teichCharacter (R := R) p ((residueUnits R).comp psi)) g) = 1
    exact Module14.removal_reduces_to_one (residueUnits R) psi _
      (fun h => (teich_character_reduction p ((residueUnits R).comp psi) h).symm) g⟩
  map_one' := Subtype.ext (map_one (Module14.removeCharacter psi
    (teichCharacter (R := R) p ((residueUnits R).comp psi))))
  map_mul' g h := Subtype.ext (map_mul (Module14.removeCharacter psi
    (teichCharacter (R := R) p ((residueUnits R).comp psi))) g h)

/-- Multiplication by the canonical lift recovers the original character. -/
theorem removed_recovers (psi : G →* Rˣ) (g : G) :
    (removedToPrincipal (R := R) p psi g : Rˣ) *
      teichCharacter (R := R) p ((residueUnits R).comp psi) g = psi g :=
  Module14.removal_recovers psi _ g

/-- On an inertia subgroup where the original character has finite image,
removal preserves finite image, with the lift now constructed. -/
theorem canonical_removal_finite_inertia (psi : G →* Rˣ) (J : Subgroup G)
    (hpsi : (Set.range (psi.comp J.subtype)).Finite) :
    (Set.range ((Module14.removeCharacter psi
      (teichCharacter (R := R) p ((residueUnits R).comp psi))).comp J.subtype)).Finite := by
  exact (Module20.removed_character_inertia (residueUnits R) psi
    (teichCharacter (R := R) p ((residueUnits R).comp psi))
    (fun g => (teich_character_reduction p ((residueUnits R).comp psi) g).symm)
    J hpsi (teich_character_finite p ((residueUnits R).comp psi))).2

/-- The actual principal-unit valued character is trivial on reduction. -/
theorem canonical_removal_congruent_one (psi : G →* Rˣ) (g : G) :
    ((removedToPrincipal (R := R) p psi g : Rˣ) : R) - 1 ∈ 𝔪 :=
  (Module20.mem_principalUnits 𝔪 _).mp (removedToPrincipal (R := R) p psi g).property

end Lift

end

end PaperIIClean.Module21

#print axioms PaperIIClean.Module21.residueUnits
#print axioms PaperIIClean.Module21.residue_kernel
#print axioms PaperIIClean.Module21.residue_exponent_ne_zero
#print axioms PaperIIClean.Module21.residue_unit_pow
#print axioms PaperIIClean.Module21.unit_root_unique
#print axioms PaperIIClean.Module21.teichRing
#print axioms PaperIIClean.Module21.teich_ring_reduction
#print axioms PaperIIClean.Module21.teichUnits
#print axioms PaperIIClean.Module21.teich_unit_reduction
#print axioms PaperIIClean.Module21.teich_units_injective
#print axioms PaperIIClean.Module21.teich_unit_pow
#print axioms PaperIIClean.Module21.teich_unit_exists_unique
#print axioms PaperIIClean.Module21.teichCharacter
#print axioms PaperIIClean.Module21.teich_character_reduction
#print axioms PaperIIClean.Module21.teich_character_finite
#print axioms PaperIIClean.Module21.removedToPrincipal
#print axioms PaperIIClean.Module21.removed_recovers
#print axioms PaperIIClean.Module21.canonical_removal_finite_inertia
#print axioms PaperIIClean.Module21.canonical_removal_congruent_one

/-! Manuscript lem:pro-p-removal. The global residual character is
restricted along the local inclusion before lifting. Every congruence
quotient of the local group cut out by the removed character is a
finite p-group. The remaining inverse-limit topology and identification
of the local coefficient ring must be supplied separately. -/
namespace PaperIIClean.Manuscript.ProPRemoval
open IsLocalRing
noncomputable section
variable {R : Type*} [CommRing R] [IsLocalRing R]
local notation "M" => maximalIdeal R
local notation "κ" => (R ⧸ maximalIdeal R)
variable (p : ℕ) [Fact (Nat.Prime p)]
variable [CharP (R ⧸ maximalIdeal R) p] [IsAdicComplete (maximalIdeal R) R]
variable [Fintype (R ⧸ maximalIdeal R)]
variable {D G : Type*} [Group D] [Group G]

theorem global_lift_removal
    (incl : D →* G) (chi : G →* κˣ) (psi : D →* Rˣ)
    (hred : (Module21.residueUnits R).comp psi = chi.comp incl)
    (J : Subgroup D) (hfinite : (Set.range (psi.comp J.subtype)).Finite) :
    (∀ d : D, ((Module14.removeCharacter (G := D) (U := Rˣ) psi
      (MonoidHom.comp (Module21.teichCharacter (R := R) (G := G) p chi) incl) d : Rˣ) : R) - 1 ∈ M) ∧
    (Set.range ((Module14.removeCharacter (G := D) (U := Rˣ) psi
      (MonoidHom.comp (Module21.teichCharacter (R := R) (G := G) p chi) incl)).comp J.subtype)).Finite := by
  have hl : (Module21.teichCharacter (R := R) (G := D) p ((Module21.residueUnits R).comp psi)) =
      (Module21.teichCharacter (R := R) (G := G) p chi).comp incl := by
    rw [hred]
    rfl
  constructor
  · intro d
    have h := Module21.canonical_removal_congruent_one (R := R) p psi d
    change ((Module14.removeCharacter (G := D) (U := Rˣ) psi
      (Module21.teichCharacter (R := R) (G := D) p ((Module21.residueUnits R).comp psi)) d : Rˣ) : R)-1 ∈ M at h
    rw [hl] at h
    exact h
  · rw [← hl]
    exact Module21.canonical_removal_finite_inertia (R := R) p psi J hfinite

/-- Every congruence image of the removed character, viewed as an
actual quotient of the decomposition group, has p-power cardinality. -/
theorem local_congruence_quotient_card
    (psi : D →* Rˣ) (hp : (p : R) ∈ M) (n : ℕ)
    [Finite (R ⧸ (maximalIdeal R)^(n+1))] :
    let f : D →* (Module20.principalUnits (maximalIdeal R) ⧸ Module20.principalLayer (maximalIdeal R) n) :=
    (QuotientGroup.mk' (Module20.principalLayer (maximalIdeal R) n)).comp
      (Module21.removedToPrincipal (R := R) (G := D) p psi)
    ∃ j : ℕ, Nat.card (D ⧸ f.ker) = p^j := by
  let f : D →* (Module20.principalUnits (maximalIdeal R) ⧸ Module20.principalLayer (maximalIdeal R) n) :=
    (QuotientGroup.mk' (Module20.principalLayer (maximalIdeal R) n)).comp
    (Module21.removedToPrincipal (R := R) (G := D) p psi)
  change ∃ j : ℕ, Nat.card (D ⧸ f.ker) = p^j
  letI : Finite (Module20.principalUnits (maximalIdeal R) ⧸
      Module20.principalLayer (maximalIdeal R) n) :=
    Module20.congruence_quotient_finite (maximalIdeal R) n
  letI : Finite (D ⧸ f.ker) :=
    Finite.of_injective (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)
  exact IsPGroup.iff_card.mp
    ((Module20.congruence_quotient_pgroup (maximalIdeal R) p hp n).of_injective
      (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f))

end
end PaperIIClean.Manuscript.ProPRemoval
#print axioms PaperIIClean.Manuscript.ProPRemoval.global_lift_removal
#print axioms PaperIIClean.Manuscript.ProPRemoval.local_congruence_quotient_card
