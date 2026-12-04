import PaperIIClean.LocalOrdinaryAlgebra
import PaperIIClean.ResidualFrobeniusDensity
import Mathlib.GroupTheory.PGroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Compactness.Compact
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-!
# Ordinary characters: congruence groups and compact kernels

Paper II, lemmas `lem:local-weightzero` and `lem:pro-p-removal`.
The ideal-power computations and the finite p-group quotients are actual
algebraic constructions. No local reciprocity, Teichmuller existence,
or p-adic Hodge theorem is asserted here.
-/

namespace PaperIIClean.Module20

section IdealPowers

variable {R : Type*} [CommRing R]

/-- The binomial formula for a square-zero increment. -/
theorem square_zero_power (x : R) (hx : x*x = 0) (n : ℕ) :
    (1+x)^n = 1+(n : R)*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      (1+(n : R)*x)*(1+x) = 1+((n : R)+1)*x+(n : R)*(x*x) := by ring
      _ = 1+((n : R)+1)*x := by rw [hx, mul_zero, add_zero]

/-- An increment in a positive ideal power has square zero modulo the
next power. This holds in mixed characteristic as well. -/
theorem increment_square_mem (I : Ideal R) (n : ℕ) (hn : n ≠ 0)
    (x : R) (hx : x ∈ I^n) : x*x ∈ I^(n+1) := by
  have hxI : x ∈ I := Ideal.pow_le_self hn hx
  rw [pow_succ]
  exact Ideal.mul_mem_mul hx hxI

/-- Multiplication by p raises the filtration when p belongs to I. -/
theorem prime_increment_mem (I : Ideal R) (p n : ℕ) (hp : (p : R) ∈ I)
    (x : R) (hx : x ∈ I^n) : (p : R)*x ∈ I^(n+1) := by
  rw [pow_succ, mul_comm (p : R) x]
  exact Ideal.mul_mem_mul hx hp

/-- A p-th power raises the principal-unit filtration by at least one. -/
theorem principal_power_step (I : Ideal R) (p n : ℕ) (hp : (p : R) ∈ I)
    (hn : n ≠ 0) (u : R) (hu : u-1 ∈ I^n) : u^p-1 ∈ I^(n+1) := by
  let f := Ideal.Quotient.mk (I^(n+1))
  have hx : f (u-1)*f (u-1) = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (increment_square_mem I n hn (u-1) hu)
  have hpX : (p : R ⧸ I^(n+1))*f (u-1) = 0 := by
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (prime_increment_mem I p n hp (u-1) hu)
    simpa only [map_mul, map_natCast] using he
  have he : f u = 1+f (u-1) := by rw [map_sub, map_one]; ring
  have hpow : f u ^ p = 1 := by
    rw [he, square_zero_power _ hx, hpX, add_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (u^p-1) = 0
  rw [map_sub, map_pow, map_one, hpow, sub_self]

/-- Iteration: u^(p^n) is 1 modulo I^(n+1) whenever u is 1 modulo I. -/
theorem principal_power_iterate (I : Ideal R) (p : ℕ) (hp : (p : R) ∈ I)
    (u : R) (hu : u-1 ∈ I) (n : ℕ) : u^(p^n)-1 ∈ I^(n+1) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ p n, pow_mul]
    exact principal_power_step I p (n+1) hp (Nat.succ_ne_zero n) (u^(p^n)) ih

/-- Membership in the increment ideal is equivalent to congruence to one. -/
theorem congruence_one_iff (I : Ideal R) (u : R) :
    Ideal.Quotient.mk I u = 1 ↔ u-1 ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]

end IdealPowers

section CongruenceGroups

variable {R : Type*} [CommRing R]

/-- The actual subgroup of units congruent to one modulo I. -/
def principalUnits (I : Ideal R) : Subgroup Rˣ :=
  (Units.map (Ideal.Quotient.mk I).toMonoidHom).ker

/-- Its defining property in the underlying ring. -/
theorem mem_principalUnits (I : Ideal R) (u : Rˣ) :
    u ∈ principalUnits I ↔ (u : R)-1 ∈ I := by
  change Units.map (Ideal.Quotient.mk I).toMonoidHom u = 1 ↔ (u : R)-1 ∈ I
  rw [← congruence_one_iff I (u : R)]
  constructor
  · intro h
    exact congrArg (fun v : (R ⧸ I)ˣ => (v : R ⧸ I)) h
  · intro h
    apply Units.ext
    exact h

/-- Reduction of principal units modulo a higher ideal power. -/
def principalReduction (I : Ideal R) (n : ℕ) :
    principalUnits I →* (R ⧸ I^(n+1))ˣ :=
  (Units.map (Ideal.Quotient.mk (I^(n+1))).toMonoidHom).comp (principalUnits I).subtype

/-- The congruence subgroup inside the principal-unit group. -/
def principalLayer (I : Ideal R) (n : ℕ) : Subgroup (principalUnits I) :=
  (principalReduction I n).ker

/-- The congruence subgroup consists precisely of increments in I^(n+1). -/
theorem mem_principalLayer (I : Ideal R) (n : ℕ) (u : principalUnits I) :
    u ∈ principalLayer I n ↔ ((u : Rˣ) : R)-1 ∈ I^(n+1) := by
  change (u : Rˣ) ∈ principalUnits (I^(n+1)) ↔ _
  exact mem_principalUnits _ _

/-- The successive congruence kernels form a descending filtration. -/
theorem principalLayer_mono (I : Ideal R) (m n : ℕ) (h : m ≤ n) :
    principalLayer I n ≤ principalLayer I m := by
  intro u hu
  apply (mem_principalLayer I m u).mpr
  exact Ideal.pow_le_pow_right (by omega : m+1 ≤ n+1)
    ((mem_principalLayer I n u).mp hu)

/-- The actual quotient of principal units by a congruence kernel is a
p-group, even before using finiteness of the residue rings. -/
theorem congruence_quotient_pgroup (I : Ideal R) (p : ℕ) (hp : (p : R) ∈ I)
    (n : ℕ) : IsPGroup p (principalUnits I ⧸ principalLayer I n) := by
  intro g
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (principalLayer I n) g
  refine ⟨n, ?_⟩
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply (mem_principalLayer I n (u^(p^n))).mpr
  have hu := (mem_principalUnits I (u : Rˣ)).mp u.property
  simpa using principal_power_iterate I p hp ((u : Rˣ) : R) hu n

/-- Finiteness follows by injecting the group quotient into the units of
the actual residue ring, assuming this residue ring is finite. -/
theorem congruence_quotient_finite (I : Ideal R) (n : ℕ) [Finite (R ⧸ I^(n+1))] :
    Finite (principalUnits I ⧸ principalLayer I n) := by
  let : Finite (R ⧸ I^(n+1))ˣ := Finite.of_injective
    (fun u : (R ⧸ I^(n+1))ˣ => (u : R ⧸ I^(n+1))) Units.val_injective
  exact Finite.of_injective (QuotientGroup.kerLift (principalReduction I n))
    (QuotientGroup.kerLift_injective (principalReduction I n))

/-- A finite congruence quotient has order a power of p. -/
theorem congruence_quotient_card (I : Ideal R) (p : ℕ) [Fact (Nat.Prime p)]
    (hp : (p : R) ∈ I) (n : ℕ) [Finite (R ⧸ I^(n+1))] :
    ∃ j : ℕ, Nat.card (principalUnits I ⧸ principalLayer I n) = p^j := by
  let : Finite (principalUnits I ⧸ principalLayer I n) := congruence_quotient_finite I n
  exact IsPGroup.iff_card.mp (congruence_quotient_pgroup I p hp n)

/-- Every surjective homomorphism whose kernel contains one congruence
layer has p-group codomain. This is the algebraic cofinal-kernel step;
cofinality among open kernels is a separate local-topological input. -/
theorem quotient_of_principal_units_pgroup {Q : Type*} [Group Q]
    (I : Ideal R) (p : ℕ) (hp : (p : R) ∈ I)
    (f : principalUnits I →* Q) (hf : Function.Surjective f)
    (h : ∃ n, principalLayer I n ≤ f.ker) : IsPGroup p Q := by
  obtain ⟨n, hn⟩ := h
  exact (congruence_quotient_pgroup I p hp n).of_surjective
    (QuotientGroup.lift (principalLayer I n) f hn)
    (QuotientGroup.lift_surjective_of_surjective (principalLayer I n) f hf hn)

end CongruenceGroups

section CompactKernel

variable {G U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group U]

/-- The coset space of a compact group by an open subgroup is finite. -/
theorem compact_open_quotient_finite (H : Subgroup G)
    (hH : IsOpen (H : Set G)) : Finite (G ⧸ H) := by
  let : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  exact finite_of_compact_of_discrete

/-- A character trivial on an open normal subgroup of a compact group
has finite image, without assuming finiteness of its codomain. -/
theorem finite_image_open_subgroup (H : Subgroup G) [H.Normal]
    (hH : IsOpen (H : Set G)) (chi : G →* U) (hk : H ≤ chi.ker) :
    (Set.range chi).Finite := by
  let : Finite (G ⧸ H) := compact_open_quotient_finite H hH
  apply (Set.finite_range (QuotientGroup.lift H chi hk)).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨QuotientGroup.mk' H g, rfl⟩

end CompactKernel

section Removal

variable {G U V : Type*} [Group G] [CommGroup U] [Group V]

/-- Character removal is simultaneously trivial after reduction and
finite on the specified inertia subgroup. Both conclusions are proved
using the previously checked character constructions. -/
theorem removed_character_inertia (red : U →* V) (psi lift : G →* U)
    (hred : ∀ g, red (psi g) = red (lift g)) (J : Subgroup G)
    (hpsi : (Set.range (psi.comp J.subtype)).Finite)
    (hlift : (Set.range lift).Finite) :
    (∀ g, red (Module14.removeCharacter psi lift g) = 1) ∧
      (Set.range ((Module14.removeCharacter psi lift).comp J.subtype)).Finite := by
  constructor
  · exact Module14.removal_reduces_to_one red psi lift hred
  · have hL := Module14.finite_image_restriction J.subtype lift hlift
    have he := Module14.removal_finite_image (psi.comp J.subtype) (lift.comp J.subtype) hpsi hL
    change (Set.range (Module14.removeCharacter (psi.comp J.subtype) (lift.comp J.subtype))).Finite
    exact he

end Removal

end PaperIIClean.Module20

#print axioms PaperIIClean.Module20.square_zero_power
#print axioms PaperIIClean.Module20.increment_square_mem
#print axioms PaperIIClean.Module20.prime_increment_mem
#print axioms PaperIIClean.Module20.principal_power_step
#print axioms PaperIIClean.Module20.principal_power_iterate
#print axioms PaperIIClean.Module20.congruence_one_iff
#print axioms PaperIIClean.Module20.principalUnits
#print axioms PaperIIClean.Module20.mem_principalUnits
#print axioms PaperIIClean.Module20.principalReduction
#print axioms PaperIIClean.Module20.principalLayer
#print axioms PaperIIClean.Module20.mem_principalLayer
#print axioms PaperIIClean.Module20.principalLayer_mono
#print axioms PaperIIClean.Module20.congruence_quotient_pgroup
#print axioms PaperIIClean.Module20.congruence_quotient_finite
#print axioms PaperIIClean.Module20.congruence_quotient_card
#print axioms PaperIIClean.Module20.quotient_of_principal_units_pgroup
#print axioms PaperIIClean.Module20.compact_open_quotient_finite
#print axioms PaperIIClean.Module20.finite_image_open_subgroup
#print axioms PaperIIClean.Module20.removed_character_inertia

/-! lem:local-weightzero. Separate the elementary reciprocity
deduction from the external local de Rham classification. If the
unit-group restriction is the product of the labelled algebraic
characters and a finite-order factor on an open subgroup, the
zero-weight case has finite image on inertia. -/
namespace PaperIIClean.Manuscript.LocalWeightZero
open scoped BigOperators
variable {U G E I : Type*} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [CompactSpace U] [Group G] [Field E] [Fintype I]

theorem zero_weight_character_on_open_subgroup
    (H : Subgroup U) [H.Normal] (hH : IsOpen (H : Set U))
    (chi : U →* Eˣ) (algebraic : I → U →* Eˣ) (weight : I → ℤ)
    (hweight : ∀ i, weight i = 0)
    (hformula : ∀ u ∈ H, chi u = ∏ i, (algebraic i u)^(weight i)) :
    (Set.range chi).Finite := by
  apply Module20.finite_image_open_subgroup H hH chi
  intro u hu
  change chi u = 1
  rw [hformula u hu]
  simp [hweight]

/-- The finite image conclusion transports to inertia via an equality
of character images supplied by local reciprocity. No group lift from
the abelianization into inertia is assumed. -/
theorem inertia_finite_of_reciprocity
    (H : Subgroup U) [H.Normal] (hH : IsOpen (H : Set U))
    (chi : U →* Eˣ) (algebraic : I → U →* Eˣ) (weight : I → ℤ)
    (hweight : ∀ i, weight i = 0)
    (hformula : ∀ u ∈ H, chi u = ∏ i, (algebraic i u)^(weight i))
    (psi : G →* Eˣ) (J : Subgroup G)
    (hrec : Set.range (psi.comp J.subtype) = Set.range chi) :
    (Set.range (psi.comp J.subtype)).Finite := by
  rw [hrec]
  exact zero_weight_character_on_open_subgroup H hH chi algebraic weight hweight hformula

end PaperIIClean.Manuscript.LocalWeightZero
#print axioms PaperIIClean.Manuscript.LocalWeightZero.inertia_finite_of_reciprocity


/-! Full finite-order factor in the local weight-zero argument.
The local algebraicity formula and reciprocity image identity are
the cited inputs, not axioms. The finite image deduction is proved. -/
namespace PaperIIClean.Manuscript.LocalWeightZero
open scoped BigOperators Pointwise
noncomputable section
variable {U G E I : Type*} [CommGroup U] [TopologicalSpace U]
  [IsTopologicalGroup U] [CompactSpace U] [Group G] [Field E] [Fintype I]

theorem inertia_finite_with_finite_factor
    (H : Subgroup U) [H.Normal] (hH : IsOpen (H : Set U))
    (chi : U →* Eˣ) (algebraic : I → U →* Eˣ) (weight : I → ℤ)
    (eta : H →* Eˣ) (hEta : (Set.range eta).Finite)
    (hweight : ∀ i, weight i = 0)
    (hformula : ∀ u : H, chi (u : U) =
      eta u * ∏ i, (algebraic i (u : U))^(weight i))
    (psi : G →* Eˣ) (J : Subgroup G)
    (hrec : Set.range (psi.comp J.subtype) = Set.range chi) :
    (Set.range (psi.comp J.subtype)).Finite := by
  classical
  have hrestriction (u : H) : chi (u : U) = eta u := by
    rw [hformula u]
    simp [hweight]
  letI : Finite (U ⧸ H) := Module20.compact_open_quotient_finite H hH
  let r : (U ⧸ H) → U := fun q =>
    Classical.choose (QuotientGroup.mk'_surjective H q)
  have hr (q : U ⧸ H) : QuotientGroup.mk' H (r q) = q :=
    Classical.choose_spec (QuotientGroup.mk'_surjective H q)
  rw [hrec]
  apply ((Set.finite_range (fun q : U ⧸ H => chi (r q))).mul hEta).subset
  rintro _ ⟨u,rfl⟩
  let q := QuotientGroup.mk' H u
  have hq : (u : U ⧸ H) = (r q : U ⧸ H) := (hr q).symm
  have hmem : u / r q ∈ H := QuotientGroup.eq_iff_div_mem.mp hq
  let v : H := ⟨u / r q,hmem⟩
  have he : chi u = chi (r q) * eta v := by
    rw [← hrestriction v,← map_mul]
    congr 1
    change u = r q * (u / r q)
    rw [mul_comm (r q) (u / r q), div_eq_mul_inv, mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨chi (r q),⟨q,rfl⟩,eta v,⟨v,rfl⟩,he.symm⟩

end
end PaperIIClean.Manuscript.LocalWeightZero
#print axioms PaperIIClean.Manuscript.LocalWeightZero.inertia_finite_with_finite_factor
