import Mathlib.NumberTheory.LocalField.Basic
import PaperIIClean.TeichmullerCharacter
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic

/-!
# Principal units and the adic topology

The topology on units and their subgroups is the actual Mathlib topology.
We prove the finite-quotient criterion needed in `lem:pro-p-removal`,
including continuity of the canonical character removal when residue
reduction is continuous into the discrete residue units. The arithmetic
instantiation at the particular coefficient field remains a separate task.
-/

namespace PaperIIClean.Module22

open Filter Topology

section AdicPowers

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- Principal-unit p-power iterates converge to one in the adic ring. -/
theorem ring_principal_power_tendsto (I : Ideal R) (hI : IsAdic I)
    (p : ℕ) (hp : (p : R) ∈ I) (u : R) (hu : u-1 ∈ I) :
    Tendsto (fun n : ℕ => u^(p^n)) atTop (𝓝 (1 : R)) := by
  rw [(hI.hasBasis_nhds (1 : R)).tendsto_right_iff]
  intro m _
  filter_upwards [eventually_ge_atTop m] with n hn
  refine ⟨u^(p^n)-1, ?_, ?_⟩
  · exact Ideal.pow_le_pow_right (by omega : m ≤ n+1)
      (Module20.principal_power_iterate I p hp u hu n)
  · ring

/-- Convergence in the units topology requires both the value and inverse
value to converge. Both follow from the principal-unit filtration. -/
theorem units_principal_power_tendsto (I : Ideal R) (hI : IsAdic I)
    (p : ℕ) (hp : (p : R) ∈ I) (u : Rˣ)
    (hu : u ∈ Module20.principalUnits I) :
    Tendsto (fun n : ℕ => u^(p^n)) atTop (𝓝 (1 : Rˣ)) := by
  have ha := (Module20.mem_principalUnits I u).mp hu
  have hb := (Module20.mem_principalUnits I u⁻¹).mp
    ((Module20.principalUnits I).inv_mem hu)
  have hv : Tendsto (fun n : ℕ => ((u^(p^n) : Rˣ) : R)) atTop (𝓝 (1 : R)) := by
    simpa only [Units.val_pow_eq_pow_val] using ring_principal_power_tendsto I hI p hp (u : R) ha
  have hi : Tendsto (fun n : ℕ => (((u⁻¹) ^ (p^n) : Rˣ) : R)) atTop (𝓝 (1 : R)) := by
    simpa only [Units.val_pow_eq_pow_val] using
      ring_principal_power_tendsto I hI p hp ((u⁻¹ : Rˣ) : R) hb
  have ho : Tendsto (fun n : ℕ => MulOpposite.op (((u⁻¹) ^ (p^n) : Rˣ) : R)) atTop
      (𝓝 (MulOpposite.op (1 : R))) :=
    MulOpposite.continuous_op.continuousAt.tendsto.comp hi
  change Tendsto (fun n : ℕ => u^(p^n)) atTop
    (@nhds Rˣ (TopologicalSpace.induced (Units.embedProduct R) inferInstance) 1)
  rw [nhds_induced, tendsto_comap_iff]
  change Tendsto (fun n : ℕ => (((u^(p^n) : Rˣ) : R),
    MulOpposite.op (((u^(p^n))⁻¹ : Rˣ) : R))) atTop
    (𝓝 ((1 : R), MulOpposite.op (1 : R)))
  simpa only [inv_pow] using hv.prodMk_nhds ho

/-- Every subgroup of principal units has the same convergence property,
with the induced topology on the subgroup itself. -/
theorem subgroup_principal_power_tendsto (I : Ideal R) (hI : IsAdic I)
    (p : ℕ) (hp : (p : R) ∈ I) (H : Subgroup Rˣ)
    (hH : H ≤ Module20.principalUnits I) (u : H) :
    Tendsto (fun n : ℕ => u^(p^n)) atTop (𝓝 (1 : H)) := by
  rw [tendsto_subtype_rng]
  change Tendsto (fun n : ℕ => (u : Rˣ)^(p^n)) atTop (𝓝 (1 : Rˣ))
  exact units_principal_power_tendsto I hI p hp u (hH u.property)

/-- Every continuous discrete quotient of any principal-unit subgroup
is a p-group. No bound on the exponent of the whole unit group is asserted. -/
theorem discrete_image_pgroup {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (I : Ideal R) (hI : IsAdic I)
    (p : ℕ) (hp : (p : R) ∈ I) (H : Subgroup Rˣ)
    (hH : H ≤ Module20.principalUnits I) (f : H →* Q)
    (hf : Continuous f) (hs : Function.Surjective f) : IsPGroup p Q := by
  intro q
  obtain ⟨u, rfl⟩ := hs q
  have ht : Tendsto (fun n : ℕ => (f u)^(p^n)) atTop (𝓝 (1 : Q)) := by
    simpa only [Function.comp_def, map_pow, map_one] using
      hf.continuousAt.tendsto.comp (subgroup_principal_power_tendsto I hI p hp H hH u)
  have hopen : IsOpen ({1} : Set Q) := isOpen_discrete _
  have he := ht.eventually (hopen.mem_nhds (Set.mem_singleton (1 : Q)))
  obtain ⟨n, hn⟩ := he.exists
  exact ⟨n, hn⟩

/-- Open normal quotients carry the discrete quotient topology. -/
theorem open_normal_quotient_pgroup [IsTopologicalRing R]
    (I : Ideal R) (hI : IsAdic I) (p : ℕ) (hp : (p : R) ∈ I)
    (H : Subgroup Rˣ) (hH : H ≤ Module20.principalUnits I)
    (N : Subgroup H) [N.Normal] (hN : IsOpen (N : Set H)) :
    IsPGroup p (H ⧸ N) := by
  let : DiscreteTopology (H ⧸ N) := QuotientGroup.discreteTopology hN
  exact discrete_image_pgroup I hI p hp H hH (QuotientGroup.mk' N)
    QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N)

/-- If the subgroup is compact, all its open normal quotients are finite
of p-power order. -/
theorem compact_open_quotient_card [IsTopologicalRing R]
    (I : Ideal R) (hI : IsAdic I) (p : ℕ) [Fact (Nat.Prime p)] (hp : (p : R) ∈ I)
    (H : Subgroup Rˣ) [CompactSpace H] (hH : H ≤ Module20.principalUnits I)
    (N : Subgroup H) [N.Normal] (hN : IsOpen (N : Set H)) :
    ∃ j : ℕ, Nat.card (H ⧸ N) = p^j := by
  let : Finite (H ⧸ N) := Module20.compact_open_quotient_finite N hN
  exact IsPGroup.iff_card.mp (open_normal_quotient_pgroup I hI p hp H hH N hN)

end AdicPowers

section Image

variable {R : Type*} [CommRing R] [TopologicalSpace R]
variable {D : Type*} [Group D] [TopologicalSpace D] [CompactSpace D]

/-- The actual image of a continuous character of a compact group is compact. -/
theorem character_range_compact (phi : D →* Rˣ) (hc : Continuous phi) :
    IsCompact (phi.range : Set Rˣ) := by
  change IsCompact (Set.range phi)
  exact isCompact_range hc

/-- In a Hausdorff ring, this image is closed in the units topology. -/
theorem character_range_closed [T2Space R] (phi : D →* Rˣ) (hc : Continuous phi) :
    IsClosed (phi.range : Set Rˣ) :=
  (character_range_compact phi hc).isClosed

/-- The actual image subgroup has finite p-power open normal quotients.
This is the finite-quotient criterion for pro-p groups once the image is
known to be profinite. -/
theorem character_range_quotient_card [IsTopologicalRing R]
    (I : Ideal R) (hI : IsAdic I) (p : ℕ) [Fact (Nat.Prime p)] (hp : (p : R) ∈ I)
    (phi : D →* Rˣ) (hc : Continuous phi)
    (hphi : ∀ g, phi g ∈ Module20.principalUnits I)
    (N : Subgroup phi.range) [N.Normal] (hN : IsOpen (N : Set phi.range)) :
    ∃ j : ℕ, Nat.card (phi.range ⧸ N) = p^j := by
  let : CompactSpace phi.range := isCompact_iff_compactSpace.mp (character_range_compact phi hc)
  apply compact_open_quotient_card I hI p hp phi.range _ N hN
  rintro _ ⟨g, rfl⟩
  exact hphi g

end Image

section Removal

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] [TopologicalSpace R]
variable {D : Type*} [Group D] [TopologicalSpace D]
variable (p : ℕ) [Fact (Nat.Prime p)]
variable [CharP (R ⧸ maximalIdeal R) p]
variable [IsAdicComplete (maximalIdeal R) R]
variable [Fintype (R ⧸ maximalIdeal R)]
local notation "κ" => (R ⧸ maximalIdeal R)
local notation "𝔪" => maximalIdeal R

/-- A continuous residual character into discrete residue units has a
continuous Teichmüller lift. -/
theorem continuous_teich_character [TopologicalSpace κˣ] [DiscreteTopology κˣ]
    (chi : D →* κˣ) (hc : Continuous chi) :
    Continuous (Module21.teichCharacter (R := R) p chi) := by
  have hl : Continuous (Module21.teichUnits (R := R) p) := continuous_of_discreteTopology
  exact hl.comp hc

/-- Character removal is continuous when reduction into the discrete
residue units is continuous. The codomain is the actual principal-unit group. -/
theorem continuous_removed_character [IsTopologicalRing R]
    [TopologicalSpace κˣ] [DiscreteTopology κˣ]
    (psi : D →* Rˣ) (hc : Continuous psi)
    (hr : Continuous ((Module21.residueUnits R).comp psi)) :
    Continuous (Module21.removedToPrincipal (R := R) p psi) := by
  have hl := continuous_teich_character p ((Module21.residueUnits R).comp psi) hr
  have hm : Continuous (fun g : D => psi g *
      (Module21.teichCharacter (R := R) p ((Module21.residueUnits R).comp psi) g)⁻¹) :=
    hc.mul hl.inv
  exact hm.subtype_mk _

end Removal

end PaperIIClean.Module22

#print axioms PaperIIClean.Module22.ring_principal_power_tendsto
#print axioms PaperIIClean.Module22.units_principal_power_tendsto
#print axioms PaperIIClean.Module22.subgroup_principal_power_tendsto
#print axioms PaperIIClean.Module22.discrete_image_pgroup
#print axioms PaperIIClean.Module22.open_normal_quotient_pgroup
#print axioms PaperIIClean.Module22.compact_open_quotient_card
#print axioms PaperIIClean.Module22.character_range_compact
#print axioms PaperIIClean.Module22.character_range_closed
#print axioms PaperIIClean.Module22.character_range_quotient_card
#print axioms PaperIIClean.Module22.continuous_teich_character
#print axioms PaperIIClean.Module22.continuous_removed_character

/-! Modules 65--66: package the actual Teichmuller removal and finite
open-quotient calculation for the lower-right character in SW(iv).
The rank-one de Rham classification and the arithmetic hypotheses of
Skinner--Wiles remain separate. This does not prove the lifting theorem. -/
namespace PaperIIClean.Module65

open IsLocalRing

section Removal

variable {R : Type*} [CommRing R] [IsLocalRing R] [TopologicalSpace R]
variable {D : Type*} [Group D] [TopologicalSpace D]
variable (p : ℕ) [Fact (Nat.Prime p)]
variable [CharP (R ⧸ maximalIdeal R) p]
variable [IsAdicComplete (maximalIdeal R) R]
variable [Fintype (R ⧸ maximalIdeal R)]
local notation "κ" => (R ⧸ maximalIdeal R)
local notation "𝔪" => maximalIdeal R

/-- Continuity of the canonical removed character as a map to the full
unit group, obtained from the principal-unit-valued map. -/
theorem ordinary_removed_continuous [IsTopologicalRing R]
    [TopologicalSpace κˣ] [DiscreteTopology κˣ]
    (psi : D →* Rˣ) (hpsi : Continuous psi)
    (hr : Continuous ((Module21.residueUnits R).comp psi)) :
    Continuous (fun g : D => Module14.removeCharacter psi
      (Module21.teichCharacter (R := R) p ((Module21.residueUnits R).comp psi)) g) := by
  have hc := Module22.continuous_removed_character p psi hpsi hr
  exact continuous_subtype_val.comp hc

#check ordinary_removed_continuous

/-- Construct a continuous correction character with finite inertia
and p-power open normal quotients of its compact image. The given
residual character must be the reduction of the ordinary quotient. -/
theorem ordinary_character_removal [IsTopologicalRing R] [T2Space R]
    [CompactSpace D] [TopologicalSpace κˣ] [DiscreteTopology κˣ]
    (hI : IsAdic 𝔪) (hp : (p : R) ∈ 𝔪)
    (psi : D →* Rˣ) (chi : D →* κˣ)
    (hred : (Module21.residueUnits R).comp psi = chi)
    (hpsi : Continuous psi)
    (hchi : Continuous chi)
    (J : Subgroup D) (hJ : (Set.range (psi.comp J.subtype)).Finite) :
    ∃ phi : D →* Rˣ, Continuous phi ∧
      (∀ g, phi g * Module21.teichCharacter (R := R) p chi g = psi g) ∧
      (∀ g, phi g ∈ Module20.principalUnits 𝔪) ∧
      (Set.range (phi.comp J.subtype)).Finite ∧
      IsClosed (phi.range : Set Rˣ) ∧
      (∀ (N : Subgroup phi.range) [N.Normal],
        IsOpen (N : Set phi.range) →
        ∃ j : ℕ, Nat.card (phi.range ⧸ N) = p^j) := by
  let phi : D →* Rˣ := Module14.removeCharacter psi
    (Module21.teichCharacter (R := R) p ((Module21.residueUnits R).comp psi))
  have hr : Continuous ((Module21.residueUnits R).comp psi) := by
    rw [hred]
    exact hchi
  have hc : Continuous phi := ordinary_removed_continuous p psi hpsi hr
  have hprincipal : ∀ g, phi g ∈ Module20.principalUnits 𝔪 :=
    fun g => (Module21.removedToPrincipal (R := R) p psi g).property
  refine ⟨phi, hc, ?_, hprincipal, ?_, Module22.character_range_closed phi hc, ?_⟩
  · intro g
    rw [← hred]
    exact Module14.removal_recovers psi _ g
  · exact Module21.canonical_removal_finite_inertia p psi J hJ
  · intro N hN hopen
    exact Module22.character_range_quotient_card 𝔪 hI p hp phi hc hprincipal N hopen

#check ordinary_character_removal

end Removal
end PaperIIClean.Module65

#print axioms PaperIIClean.Module65.ordinary_removed_continuous
#print axioms PaperIIClean.Module65.ordinary_character_removal


/-! Manuscript #43: assemble the global Teichmuller lift, local removal,
and the actual continuous compact image, using Modules 20--22 and 65.
The coefficient ring is the ring of integers with its adic topology;
its standard structural instances are kept explicit. -/
namespace PaperIIClean.Manuscript.ProPRemoval
open IsLocalRing
noncomputable section
variable {R : Type*} [CommRing R] [IsLocalRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [T2Space R]
variable {D G : Type*} [Group D] [Group G] [TopologicalSpace D] [CompactSpace D]
variable (p : ℕ) [Fact (Nat.Prime p)]
variable [CharP (R ⧸ maximalIdeal R) p]
variable [IsAdicComplete (maximalIdeal R) R]
variable [Fintype (R ⧸ maximalIdeal R)]
local notation "κ" => (R ⧸ maximalIdeal R)
local notation "𝔪" => maximalIdeal R
/-- The finite open-normal-quotient criterion, using the same
unit-group topology as Module22.character_range_quotient_card. -/
def imageOpenQuotients (p : ℕ) (phi : D →* Rˣ) : Prop :=
  ∀ (N : Subgroup phi.range) [N.Normal],
    IsOpen (N : Set phi.range) →
    ∃ j : ℕ, Nat.card (phi.range ⧸ N) = p^j

theorem global_removal_compact_image
    [TopologicalSpace κˣ] [DiscreteTopology κˣ]
    (hI : IsAdic 𝔪) (hp : (p : R) ∈ 𝔪)
    (incl : D →* G) (chi : G →* κˣ) (psi : D →* Rˣ)
    (hred : (Module21.residueUnits R).comp psi = chi.comp incl)
    (hpsi : Continuous psi) (hchi : Continuous (chi.comp incl))
    (J : Subgroup D) (hJ : (Set.range (psi.comp J.subtype)).Finite) :
    let phi : D →* Rˣ := Module14.removeCharacter psi
      ((Module21.teichCharacter (R := R) p chi).comp incl)
    Continuous (fun d : D => (phi d : Rˣ)) ∧
      (∀ d, phi d * Module21.teichCharacter (R := R) p chi (incl d) = psi d) ∧
      (∀ d, ((phi d : Rˣ) : R)-1 ∈ 𝔪) ∧
      (Set.range (phi.comp J.subtype)).Finite ∧
      IsCompact (phi.range : Set Rˣ) ∧ IsClosed (phi.range : Set Rˣ) ∧
      imageOpenQuotients (R := R) p phi := by
  let phi : D →* Rˣ := Module14.removeCharacter psi
    ((Module21.teichCharacter (R := R) p chi).comp incl)
  change Continuous (fun d : D => (phi d : Rˣ)) ∧
    (∀ d, phi d * Module21.teichCharacter (R := R) p chi (incl d) = psi d) ∧
    (∀ d, ((phi d : Rˣ) : R)-1 ∈ 𝔪) ∧
    (Set.range (phi.comp J.subtype)).Finite ∧
    IsCompact (phi.range : Set Rˣ) ∧ IsClosed (phi.range : Set Rˣ) ∧
    imageOpenQuotients (R := R) p phi
  have hl : Module21.teichCharacter (R := R) p ((Module21.residueUnits R).comp psi) =
      (Module21.teichCharacter (R := R) p chi).comp incl := by
    rw [hred]
    rfl
  have hr : Continuous ((Module21.residueUnits R).comp psi) := by
    rw [hred]
    exact hchi
  have hc : Continuous (fun d : D => (phi d : Rˣ)) := by
    have hh := Module65.ordinary_removed_continuous p psi hpsi hr
    rw [hl] at hh
    exact hh
  obtain ⟨hprincipal,hfinite⟩ := global_lift_removal p incl chi psi hred J hJ
  refine ⟨hc,?_,hprincipal,hfinite,Module22.character_range_compact phi hc,
    Module22.character_range_closed phi hc,?_⟩
  · intro d
    exact Module14.removal_recovers psi _ d
  · unfold imageOpenQuotients
    intro N hN hopen
    apply Module22.character_range_quotient_card 𝔪 hI p hp phi hc _ N hopen
    intro d
    exact (Module20.mem_principalUnits 𝔪 _).mpr (hprincipal d)

end
end PaperIIClean.Manuscript.ProPRemoval
#print axioms PaperIIClean.Manuscript.ProPRemoval.global_removal_compact_image


/-! The compact image really is a topological quotient of D, and
is profinite when the coefficient ring is totally disconnected. -/
namespace PaperIIClean.Manuscript.ProPRemoval
open Topology
variable {R : Type*} [CommRing R] [TopologicalSpace R]
  [T2Space R] [TotallyDisconnectedSpace R]
variable {D : Type*} [Group D] [TopologicalSpace D] [CompactSpace D]

theorem compact_character_profinite_quotient
    (phi : D →* Rˣ) (hc : Continuous phi) :
    CompactSpace phi.range ∧ TotallyDisconnectedSpace phi.range ∧
      IsQuotientMap (fun d : D => (⟨phi d, ⟨d,rfl⟩⟩ : phi.range)) := by
  letI : TotallyDisconnectedSpace Rᵐᵒᵖ :=
    (MulOpposite.opHomeomorph.symm.isEmbedding).isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  letI : TotallyDisconnectedSpace Rˣ :=
    (Units.isEmbedding_embedProduct (M := R)).isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have hc' : Continuous (fun d : D => (⟨phi d,⟨d,rfl⟩⟩ : phi.range)) :=
    hc.subtype_mk _
  have hs : Function.Surjective (fun d : D => (⟨phi d,⟨d,rfl⟩⟩ : phi.range)) := by
    rintro ⟨x,⟨d,rfl⟩⟩
    exact ⟨d,rfl⟩
  exact ⟨isCompact_iff_compactSpace.mp (Module22.character_range_compact phi hc),
    inferInstance, IsQuotientMap.of_surjective_continuous hs hc'⟩

end PaperIIClean.Manuscript.ProPRemoval
#print axioms PaperIIClean.Manuscript.ProPRemoval.compact_character_profinite_quotient


/-! Manuscript #43: the adic topology itself provides clopen
separation and continuity of reduction. No continuity of the residual
character or disconnectedness of the coefficient ring is assumed. -/
namespace PaperIIClean.Manuscript.ProPRemoval
open Filter Topology IsLocalRing
noncomputable section
variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

theorem adic_totally_disconnected (I : Ideal R) (hI : IsAdic I) :
    TotallyDisconnectedSpace R := by
  have hsep : TotallySeparatedSpace R := by
    apply totallySeparatedSpace_iff_exists_isClopen.mpr
    intro x y hxy
    have hz : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hU : ({y-x} : Set R)ᶜ ∈ 𝓝 (0 : R) :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa [eq_comm] using hz)
    obtain ⟨n,hn⟩ := (isAdic_iff.mp hI).2 _ hU
    have ho : IsOpen ((I ^ n : Ideal R) : Set R) := (isAdic_iff.mp hI).1 n
    have hc : IsClosed ((I ^ n : Ideal R) : Set R) :=
      AddSubgroup.isClosed_of_isOpen (I ^ n).toAddSubgroup ho
    refine ⟨(fun t : R => t-x) ⁻¹' ((I ^ n : Ideal R) : Set R),
      ⟨hc.preimage (continuous_id.sub continuous_const),
       ho.preimage (continuous_id.sub continuous_const)⟩,?_,?_⟩
    · change x-x ∈ I ^ n
      rw [sub_self]
      exact (I ^ n).zero_mem
    · change y-x ∉ I ^ n
      intro hy
      exact (hn hy) rfl
  letI := hsep
  infer_instance

variable [IsLocalRing R]
local notation "κ" => (R ⧸ maximalIdeal R)
local notation "𝔪" => maximalIdeal R

theorem residue_units_continuous [TopologicalSpace κˣ] [DiscreteTopology κˣ]
    (hI : IsAdic 𝔪) : Continuous (Module21.residueUnits R) := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hm : IsOpen (𝔪 : Set R) := by
    simpa using (isAdic_iff.mp hI).1 1
  have hf : Continuous (fun y : Rˣ => (y : R)-(x : R)) :=
    Units.continuous_val.sub continuous_const
  have hn : {y : Rˣ | (y : R)-(x : R) ∈ 𝔪} ∈ 𝓝 x :=
    (hm.preimage hf).mem_nhds (by simp)
  filter_upwards [hn] with y hy
  have he : Module21.residueUnits R y = Module21.residueUnits R x := by
    apply Units.ext
    change Ideal.Quotient.mk 𝔪 (y : R) = Ideal.Quotient.mk 𝔪 (x : R)
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  change Module21.residueUnits R y ∈ U
  rw [he]
  exact hx

end
end PaperIIClean.Manuscript.ProPRemoval
#print axioms PaperIIClean.Manuscript.ProPRemoval.adic_totally_disconnected
#print axioms PaperIIClean.Manuscript.ProPRemoval.residue_units_continuous


/-! Assemble the exact removal character with its actual compact
pro-p image, using the finite open-normal-quotient characterization.
The coefficient ring's standard finite local ring structures are
explicit: complete adic local ring, finite residue field of char p,
and Hausdorff adic topology. -/
namespace PaperIIClean.Manuscript.ProPRemoval
open Topology IsLocalRing
noncomputable section
variable {R : Type*} [CommRing R] [IsLocalRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [T2Space R]
variable {D G : Type*} [Group D] [Group G] [TopologicalSpace D] [CompactSpace D]
variable (p : ℕ) [Fact (Nat.Prime p)]
local notation "κ" => (R ⧸ maximalIdeal R)
local notation "𝔪" => maximalIdeal R
variable [CharP (R ⧸ maximalIdeal R) p]
variable [IsAdicComplete (maximalIdeal R) R]
variable [Fintype (R ⧸ maximalIdeal R)]

def IsProPQuotientImage (p : ℕ) (phi : D →* Rˣ) : Prop :=
  CompactSpace phi.range ∧ TotallyDisconnectedSpace phi.range ∧
  IsQuotientMap (fun d : D => (⟨phi d,⟨d,rfl⟩⟩ : phi.range)) ∧
  imageOpenQuotients (R := R) p phi

theorem canonical_global_removal_pro_p
    [TopologicalSpace κˣ] [DiscreteTopology κˣ]
    (hI : IsAdic 𝔪) (incl : D →* G) (chi : G →* κˣ) (psi : D →* Rˣ)
    (hred : (Module21.residueUnits R).comp psi = chi.comp incl)
    (hpsi : Continuous psi)
    (J : Subgroup D) (hJ : (Set.range (psi.comp J.subtype)).Finite) :
    let phi : D →* Rˣ := Module14.removeCharacter psi
      ((Module21.teichCharacter (R := R) p chi).comp incl)
    Continuous phi ∧
      (∀ d, phi d * Module21.teichCharacter (R := R) p chi (incl d) = psi d) ∧
      (∀ d, ((phi d : Rˣ) : R)-1 ∈ 𝔪) ∧
      (Set.range (phi.comp J.subtype)).Finite ∧
      IsClosed (phi.range : Set Rˣ) ∧ IsProPQuotientImage (R := R) p phi := by
  have hp : (p : R) ∈ 𝔪 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast]
    exact CharP.cast_eq_zero κ p
  have hchi : Continuous (chi.comp incl) := by
    rw [← hred]
    exact (residue_units_continuous (R := R) hI).comp hpsi
  let phi : D →* Rˣ := Module14.removeCharacter psi
    ((Module21.teichCharacter (R := R) p chi).comp incl)
  obtain ⟨hc,hrecover,hprincipal,hfinite,_,hclosed,hquot⟩ :=
    global_removal_compact_image p hI hp incl chi psi hred hpsi hchi J hJ
  letI : TotallyDisconnectedSpace R := adic_totally_disconnected 𝔪 hI
  obtain ⟨hcompact,hdisconnected,hmap⟩ :=
    compact_character_profinite_quotient phi hc
  exact ⟨hc,hrecover,hprincipal,hfinite,hclosed,hcompact,hdisconnected,hmap,hquot⟩

end
end PaperIIClean.Manuscript.ProPRemoval
#print axioms PaperIIClean.Manuscript.ProPRemoval.canonical_global_removal_pro_p


/-! In the normed nonarchimedean coefficient field the actual ring
of integers has the maximal-ideal-adic topology: its ideal powers
are precisely the closed balls of uniformizer-power radius. -/
namespace PaperIIClean.Manuscript.ProPRemoval
open Filter Topology IsLocalRing Valued.integer
open scoped NormedField Valued
variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
  [IsDiscreteValuationRing 𝒪[E]]

theorem coefficient_integer_isAdic :
    IsAdic (maximalIdeal 𝒪[E]) := by
  obtain ⟨pi,hpi⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have hpos : 0 < ‖pi‖ := norm_irreducible_pos hpi
  have hlt : ‖pi‖ < 1 := norm_irreducible_lt_one hpi
  apply isAdic_iff.mpr
  constructor
  · intro n
    rw [hpi.maximalIdeal_pow_eq_closedBall_pow n]
    exact IsUltrametricDist.isOpen_closedBall 0 (pow_ne_zero n hpos.ne')
  · intro U hU
    obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one heps hlt
    refine ⟨n,?_⟩
    rw [hpi.maximalIdeal_pow_eq_closedBall_pow n]
    intro x hx
    apply hball
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hn)

end PaperIIClean.Manuscript.ProPRemoval
#print axioms PaperIIClean.Manuscript.ProPRemoval.coefficient_integer_isAdic


/-! The complete coefficient integer ring follows from properness of
the local normed field.  This is the compact nested-coset argument used
in Mathlib's LocalField.Basic, applied to the same normed valuation
ring as coefficient_integer_isAdic. -/
namespace PaperIIClean.Manuscript.ProPRemoval
open Filter Topology IsLocalRing Valued.integer
open scoped NormedField Valued Pointwise
noncomputable section
variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
  [ProperSpace E] [IsDiscreteValuationRing 𝒪[E]]

theorem coefficient_integer_compact : CompactSpace 𝒪[E] := by
  apply isCompact_iff_compactSpace.mp
  have he : (𝒪[E] : Set E) = Metric.closedBall 0 1 := by
    ext x
    change x ∈ 𝒪[E] ↔ x ∈ Metric.closedBall (0 : E) 1
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (Valued.integer.mem_iff (K := E) (x := x))
  rw [he]
  exact isCompact_closedBall 0 1

theorem coefficient_integer_residue_finite : Finite (𝒪[E] ⧸ maximalIdeal 𝒪[E]) := by
  letI : (Valued.v (R := E) (Γ₀ := NNReal)).RankOne :=
    inferInstanceAs (NormedField.valuation (K := E)).RankOne
  letI : CompactSpace 𝒪[E] := coefficient_integer_compact
  exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K := E) (Γ₀ := NNReal)).mp (inferInstance : CompactSpace 𝒪[E])).2.2

theorem coefficient_integer_adic_complete : IsAdicComplete (maximalIdeal 𝒪[E]) 𝒪[E] := by
  letI : CompactSpace 𝒪[E] := coefficient_integer_compact
  exact
    { prec' := by
        intro f hf
        let S n : Set 𝒪[E] := f n +ᵥ (((maximalIdeal 𝒪[E]) ^ n : Ideal 𝒪[E]) : Set 𝒪[E])
        have hS n : S (n + 1) ⊆ S n := by
          apply (Set.vadd_set_subset_vadd_set_iff.mpr (Ideal.pow_le_pow_right n.le_succ)).trans
          simpa [S] using (hf n.le_succ).symm
        have h n : IsClosed (S n) :=
          (IsNoetherianRing.isClosed_ideal ((maximalIdeal 𝒪[E]) ^ n)).vadd (f n)
        obtain ⟨L,hL⟩ := (h 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hS
          (by simp [S]) h
        refine ⟨L,fun n => ?_⟩
        obtain ⟨y,hy,rfl⟩ := Set.mem_iInter.mp hL n
        simpa [SModEq.sub_mem] using hy }

end
end PaperIIClean.Manuscript.ProPRemoval
#print axioms PaperIIClean.Manuscript.ProPRemoval.coefficient_integer_compact
#print axioms PaperIIClean.Manuscript.ProPRemoval.coefficient_integer_residue_finite
#print axioms PaperIIClean.Manuscript.ProPRemoval.coefficient_integer_adic_complete


/-! Specialization of the removal lemma to the actual coefficient
integer ring. Properness and the DVR structure are standard local-field
properties; the finite residue and complete adic structures are obtained
from the preceding proofs, not assumptions on the character image. -/
namespace PaperIIClean.Manuscript.ProPRemoval
open Topology IsLocalRing
open scoped NormedField Valued
noncomputable section
variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
  [ProperSpace E] [IsDiscreteValuationRing 𝒪[E]]
variable {D G : Type*} [Group D] [Group G] [TopologicalSpace D] [CompactSpace D]
variable (p : ℕ) [Fact (Nat.Prime p)]
local notation "Ocoeff" => (Valued.integer E)
local notation "I" => maximalIdeal Ocoeff
local notation "k" => (Ocoeff ⧸ I)

theorem coefficient_integer_removal
    [CharP (↥𝒪[E] ⧸ maximalIdeal (↥𝒪[E])) p]
    [TopologicalSpace kˣ] [DiscreteTopology kˣ]
    (incl : D →* G) (chi : G →* kˣ) (psi : D →* Ocoeffˣ)
    (hred : (Module21.residueUnits Ocoeff).comp psi = chi.comp incl)
    (hpsi : Continuous psi)
    (J : Subgroup D) (hJ : (Set.range (psi.comp J.subtype)).Finite) :
    letI : Finite k := coefficient_integer_residue_finite (E := E)
    letI : Fintype k := Fintype.ofFinite k
    letI : IsAdicComplete I Ocoeff := coefficient_integer_adic_complete (E := E)
    let phi : D →* Ocoeffˣ := Module14.removeCharacter psi
      ((Module21.teichCharacter (R := Ocoeff) p chi).comp incl)
    Continuous phi ∧
      (∀ d, phi d * Module21.teichCharacter (R := Ocoeff) p chi (incl d) = psi d) ∧
      (∀ d, ((phi d : Ocoeffˣ) : Ocoeff)-1 ∈ I) ∧
      (Set.range (phi.comp J.subtype)).Finite ∧
      IsClosed (phi.range : Set Ocoeffˣ) ∧ IsProPQuotientImage (R := Ocoeff) p phi := by
  letI : Finite k := coefficient_integer_residue_finite (E := E)
  letI : Fintype k := Fintype.ofFinite k
  letI : IsAdicComplete I Ocoeff := coefficient_integer_adic_complete (E := E)
  exact canonical_global_removal_pro_p p (coefficient_integer_isAdic (E := E))
    incl chi psi hred hpsi J hJ

end
end PaperIIClean.Manuscript.ProPRemoval
#print axioms PaperIIClean.Manuscript.ProPRemoval.coefficient_integer_removal
