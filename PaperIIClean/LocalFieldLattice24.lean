import PaperIIClean.PadicLattice24
import Mathlib.NumberTheory.LocalField.Basic

/-! Stable valuation-ring lattices over a genuine nonarchimedean
local coefficient field E, not only Q_p. Work with compact orbits
in E^d, using the actual valuation ring and its DVR instance. -/
namespace PaperIIClean.Manuscript.StableLattice
open ValuativeRel
open scoped ValuativeRel
noncomputable section
variable (E : Type*) [Field E] [ValuativeRel E] [UniformSpace E]
  [IsUniformAddGroup E] [IsNonarchimedeanLocalField E]
variable (d : ℕ)

def scaledLocalCoordinates (c : E) :
    (Fin d → 𝒪[E]) →ₗ[𝒪[E]] (Fin d → E) where
  toFun x i := c * (x i : E)
  map_add' x y := by ext i; change c * ((x i : E)+(y i : E)) = _; rw [mul_add]; rfl
  map_smul' a x := by
    ext i
    change c * ((a : E) * (x i : E)) = (a : E) * (c * (x i : E))
    ring

def localCoordinateBound (c : Eˣ) : Submodule (𝒪[E]) (Fin d → E) :=
  LinearMap.range (scaledLocalCoordinates E d (c : E))

theorem mem_localCoordinateBound (c : Eˣ) (x : Fin d → E) :
    x ∈ localCoordinateBound E d c ↔ ∀ i, valuation E (x i) ≤ valuation E (c : E) := by
  constructor
  · rintro ⟨y,rfl⟩ i
    change valuation E ((c : E) * (y i : E)) ≤ valuation E (c : E)
    rw [map_mul]
    exact mul_le_of_le_one_right' (y i).property
  · intro hx
    let y : Fin d → 𝒪[E] := fun i => ⟨(c : E)⁻¹ * x i, by
      change valuation E ((c : E)⁻¹ * x i) ≤ 1
      rw [map_mul,map_inv₀,inv_mul_le_iff₀ (by rw [zero_lt_iff]; exact (map_ne_zero (valuation E)).2 c.ne_zero),mul_one]
      exact hx i⟩
    refine ⟨y,?_⟩
    ext i
    change (c : E) * ((c : E)⁻¹ * x i) = x i
    rw [← mul_assoc,mul_inv_cancel₀ c.ne_zero,one_mul]

theorem localCoordinateBound_open (c : Eˣ) :
    IsOpen (localCoordinateBound E d c : Set (Fin d → E)) := by
  have h : (localCoordinateBound E d c : Set (Fin d → E)) =
      ⋂ i : Fin d, (fun x : Fin d → E => (c : E)⁻¹ * x i) ⁻¹' (𝒪[E] : Set E) := by
    ext x
    simp only [SetLike.mem_coe, mem_localCoordinateBound, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hx i
      change valuation E ((c : E)⁻¹ * x i) ≤ 1
      rw [map_mul,map_inv₀,inv_mul_le_iff₀ (by rw [zero_lt_iff]; exact (map_ne_zero (valuation E)).2 c.ne_zero),mul_one]
      exact hx i
    · intro hx i
      have hi := hx i
      change valuation E ((c : E)⁻¹ * x i) ≤ 1 at hi
      rwa [map_mul,map_inv₀,inv_mul_le_iff₀ (by rw [zero_lt_iff]; exact (map_ne_zero (valuation E)).2 c.ne_zero),mul_one] at hi
  rw [h]
  apply isOpen_iInter_of_finite
  intro i
  exact (Valued.isOpen_integer E).preimage (continuous_const.mul (continuous_apply i))

theorem actual_local_field_stable_lattice
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (rho : Representation (𝒪[E]) G (Fin d → E))
    (S : Finset (Fin d → E))
    (hc : ∀ x, Continuous (fun g : G => rho g x))
    (hs : Submodule.span E (S : Set (Fin d → E)) = ⊤) :
    (orbitSpan rho (S : Set (Fin d → E))).FG ∧
      Submodule.span E (orbitSpan rho (S : Set (Fin d → E)) : Set (Fin d → E)) = ⊤ ∧
      (∀ g x, x ∈ orbitSpan rho (S : Set (Fin d → E)) →
        rho g x ∈ orbitSpan rho (S : Set (Fin d → E))) := by
  classical
  have hcover (x : Fin d → E) : ∃ c : Eˣ, x ∈ localCoordinateBound E d c := by
    let m := max (1 : ValueGroupWithZero E) (Finset.univ.sup (fun i => valuation E (x i)))
    have hm : m ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    obtain ⟨c,hc⟩ := valuation_surjective m
    have hc0 : c ≠ 0 := by intro h; exact hm (by simpa [h] using hc.symm)
    refine ⟨Units.mk0 c hc0, (mem_localCoordinateBound E d _ x).mpr ?_⟩
    intro i
    change valuation E (x i) ≤ valuation E c
    rw [hc]
    calc
      valuation E (x i) ≤ Finset.univ.sup (fun j : Fin d => valuation E (x j)) :=
        Finset.le_sup (f := fun j : Fin d => valuation E (x j)) (Finset.mem_univ i)
      _ ≤ m := le_max_right _ _
  have hmono (a b : Eˣ) (h : valuation E (a : E) ≤ valuation E (b : E)) :
      localCoordinateBound E d a ≤ localCoordinateBound E d b := by
    intro x hx
    exact (mem_localCoordinateBound E d b x).mpr
      (fun i => ((mem_localCoordinateBound E d a x).mp hx i).trans h)
  have hdir : Directed (· ⊆ ·) (fun c : Eˣ => (localCoordinateBound E d c : Set (Fin d → E))) := by
    intro a b
    rcases le_total (valuation E (a : E)) (valuation E (b : E)) with h|h
    · exact ⟨b,hmono a b h,fun _ hx => hx⟩
    · exact ⟨a,fun _ hx => hx,hmono b a h⟩
  have horbit (x : Fin d → E) : ∃ c : Eˣ, ∀ g, rho g x ∈ localCoordinateBound E d c := by
    have hsub : Set.range (fun g : G => rho g x) ⊆
        ⋃ c : Eˣ, (localCoordinateBound E d c : Set (Fin d → E)) := by
      rintro _ ⟨g,rfl⟩
      obtain ⟨c,h⟩ := hcover (rho g x)
      exact Set.mem_iUnion.mpr ⟨c,h⟩
    obtain ⟨c,h⟩ := (isCompact_range (hc x)).elim_directed_cover _
      (localCoordinateBound_open E d) hsub hdir
    exact ⟨c,fun g => h ⟨g,rfl⟩⟩
  choose c hc' using horbit
  let m := max (1 : ValueGroupWithZero E) (S.sup (fun x => valuation E (c x : E)))
  have hm : m ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  obtain ⟨a,ha⟩ := valuation_surjective m
  have ha0 : a ≠ 0 := by intro h; exact hm (by simpa [h] using ha.symm)
  let u : Eˣ := Units.mk0 a ha0
  let B := localCoordinateBound E d u
  have hB : ∀ g x, x ∈ S → rho g x ∈ B := by
    intro g x hx
    apply hmono (c x) u _ (hc' x g)
    change valuation E (c x : E) ≤ valuation E a
    rw [ha]
    calc
      valuation E (c x : E) ≤ S.sup (fun y => valuation E (c y : E)) :=
        Finset.le_sup (f := fun y : Fin d → E => valuation E (c y : E)) hx
      _ ≤ m := le_max_right _ _
  letI : IsNoetherianRing (𝒪[E]) := inferInstance
  letI : IsNoetherian (𝒪[E]) B := by
    change IsNoetherian (𝒪[E]) (LinearMap.range (scaledLocalCoordinates E d (u : E)))
    let f := scaledLocalCoordinates E d (u : E)
    have hsurj : Function.Surjective f.rangeRestrict := by
      intro y
      obtain ⟨x,hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩
    exact isNoetherian_of_surjective f.rangeRestrict (LinearMap.range_eq_top.mpr hsurj)
  obtain ⟨hfg,hfull⟩ := bounded_orbit_full_rank rho (S : Set (Fin d → E)) B hB hs
  exact ⟨hfg,hfull,orbitSpan_stable rho (S : Set (Fin d → E))⟩

end
end PaperIIClean.Manuscript.StableLattice
#print axioms PaperIIClean.Manuscript.StableLattice.actual_local_field_stable_lattice
