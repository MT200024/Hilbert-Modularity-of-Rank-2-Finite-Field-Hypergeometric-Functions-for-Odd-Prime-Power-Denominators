import Mathlib.Tactic
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Paper II, authoritative manuscript uploaded 2026-11-24.
Labels: lem:Raynaud-descent, lem:Y-rankone, lem:Y-HT0.

The character eigenspace description of the toric subspace, its
stability under conjugation and commuting endomorphisms, and actual
factorization of group homomorphisms through a surjective quotient.
The geometric representation and its cyclotomic/period actions are
inputs; this file does not construct them or prove de Rham comparison.
-/

namespace PaperIIClean.Module13

section Eigenspaces

variable {K G V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The simultaneous character eigenspace for the indicated operators. -/
def characterSubspace (rho : G → V →ₗ[K] V) (H : Set G)
    (chi : G → K) : Submodule K V where
  carrier := {v | ∀ h ∈ H, rho h v = chi h • v}
  zero_mem' := by
    change ∀ h ∈ H, rho h 0 = chi h • (0 : V)
    intro h hh
    simp
  add_mem' := by
    intro a b ha hb
    change (∀ h ∈ H, rho h a = chi h • a) at ha
    change (∀ h ∈ H, rho h b = chi h • b) at hb
    change ∀ h ∈ H, rho h (a+b) = chi h • (a+b)
    intro h hh
    rw [map_add, ha h hh, hb h hh, smul_add]
  smul_mem' := by
    intro c v hv
    change (∀ h ∈ H, rho h v = chi h • v) at hv
    change ∀ h ∈ H, rho h (c • v) = chi h • (c • v)
    intro h hh
    simp only [map_smul, hv h hh, smul_smul, mul_comm c (chi h)]

/-- A nontrivial character eigenspace in a trivial quotient is zero. -/
theorem scalar_fixed_zero (a : K) (w : W) (ha : a ≠ 1)
    (h : a • w = w) : w = 0 := by
  have hz : (a-1) • w = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.mp hz with hn | hw
  · exact False.elim (ha (sub_eq_zero.mp hn))
  · exact hw

/-- The kernel is precisely the simultaneous cyclotomic eigenspace when
    the quotient is trivial and the character is nontrivial on H. -/
theorem kernel_eq_characterSubspace (rho : G → V →ₗ[K] V) (H : Set G)
    (chi : G → K) (q : V →ₗ[K] W)
    (hker : ∀ v, q v = 0 → ∀ h ∈ H, rho h v = chi h • v)
    (hquot : ∀ h ∈ H, ∀ v, q (rho h v) = q v)
    (hnt : ∃ h ∈ H, chi h ≠ 1) :
    q.ker = characterSubspace rho H chi := by
  ext v
  change q v = 0 ↔ (∀ h ∈ H, rho h v = chi h • v)
  constructor
  · exact hker v
  · intro hv
    obtain ⟨h, hh, hn⟩ := hnt
    apply scalar_fixed_zero (chi h) (q v) hn
    calc
      chi h • q v = q (chi h • v) := (map_smul q (chi h) v).symm
      _ = q (rho h v) := by rw [hv h hh]
      _ = q v := hquot h hh v

/-- A commuting linear endomorphism preserves the character subspace. -/
theorem commuting_preserves_characterSubspace
    (rho : G → V →ₗ[K] V) (H : Set G) (chi : G → K) (f : V →ₗ[K] V)
    (hc : ∀ h ∈ H, ∀ v, rho h (f v) = f (rho h v))
    (v : V) (hv : v ∈ characterSubspace rho H chi) :
    f v ∈ characterSubspace rho H chi := by
  change (∀ h ∈ H, rho h v = chi h • v) at hv
  change ∀ h ∈ H, rho h (f v) = chi h • f v
  intro h hh
  rw [hc h hh v, hv h hh, map_smul]

end Eigenspaces

section Descent

variable {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V]

/-- A scalar-valued group character is invariant under conjugation. -/
theorem character_conjugation (chi : G →* K) (g h : G) :
    chi (g⁻¹*h*g) = chi h := by
  have hg : chi g⁻¹ * chi g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  calc
    chi (g⁻¹*h*g) = chi g⁻¹ * chi h * chi g := by simp only [map_mul]
    _ = chi h * (chi g⁻¹ * chi g) := by ring
    _ = chi h := by rw [hg, mul_one]

/-- The character subspace for a normal subgroup is stable under the
    ambient action. Normality is expressed by conjugation closure. -/
theorem normal_characterSubspace_stable (rho : G → V →ₗ[K] V)
    (H : Subgroup G) (chi : G →* K)
    (hmul : ∀ g h v, rho (g*h) v = rho g (rho h v))
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (g : G) (v : V) (hv : v ∈ characterSubspace rho (H : Set G) chi) :
    rho g v ∈ characterSubspace rho (H : Set G) chi := by
  change (∀ h ∈ H, rho h v = chi h • v) at hv
  change ∀ h ∈ H, rho h (rho g v) = chi h • rho g v
  intro h hh
  have he : h*g = g*(g⁻¹*h*g) := by group
  calc
    rho h (rho g v) = rho (h*g) v := (hmul h g v).symm
    _ = rho (g*(g⁻¹*h*g)) v := by rw [← he]
    _ = rho g (rho (g⁻¹*h*g) v) := hmul g (g⁻¹*h*g) v
    _ = rho g (chi (g⁻¹*h*g) • v) := by rw [hv _ (hnormal g h hh)]
    _ = chi h • rho g v := by rw [map_smul, character_conjugation]
omit [Group G] in
/-- Passing to a smaller subgroup enlarges the character eigenspace. -/
theorem characterSubspace_mono_subgroup (rho : G → V →ₗ[K] V)
    (chi : G → K) (H J : Set G) (hJ : J ⊆ H) :
    characterSubspace rho H chi ≤ characterSubspace rho J chi := by
  intro v hv
  change (∀ h ∈ H, rho h v = chi h • v) at hv
  change ∀ h ∈ J, rho h v = chi h • v
  intro h hh
  exact hv h (hJ hh)

end Descent

section Quotient

variable {G Q M : Type*} [Group G] [Group Q] [Monoid M]

/-- Killing the kernel of a quotient makes the action constant on fibers. -/
theorem same_quotient_same_action (pi : G →* Q) (sigma : G →* M)
    (hk : ∀ g, pi g = 1 → sigma g = 1)
    (g h : G) (he : pi g = pi h) : sigma g = sigma h := by
  have hp : pi (g*h⁻¹) = 1 := by
    simp [he]
  have hs := hk (g*h⁻¹) hp
  calc
    sigma g = sigma ((g*h⁻¹)*h) := by simp [mul_assoc]
    _ = sigma (g*h⁻¹) * sigma h := map_mul sigma _ _
    _ = sigma h := by rw [hs, one_mul]

/-- Construct the descended group homomorphism, rather than assume it. -/
theorem factor_through_surjection (pi : G →* Q) (sigma : G →* M)
    (hp : Function.Surjective pi) (hk : ∀ g, pi g = 1 → sigma g = 1) :
    ∃ tau : Q →* M, ∀ g, tau (pi g) = sigma g := by
  classical
  let s : Q → G := fun x => Classical.choose (hp x)
  have hs : ∀ x, pi (s x) = x := fun x => Classical.choose_spec (hp x)
  let tau : Q →* M :=
    { toFun := fun x => sigma (s x)
      map_one' := by
        change sigma (s 1) = 1
        calc
          sigma (s 1) = sigma 1 := same_quotient_same_action pi sigma hk _ _ (by simp [hs])
          _ = 1 := map_one sigma
      map_mul' := by
        intro x y
        rw [← map_mul]
        apply same_quotient_same_action pi sigma hk
        simp only [hs, map_mul] }
  refine ⟨tau, ?_⟩
  intro g
  change sigma (s (pi g)) = sigma g
  exact same_quotient_same_action pi sigma hk _ _ (hs (pi g))

/-- A representation trivial on the kernel of a finite quotient has finite image. -/
theorem finite_image_of_finite_quotient [Finite Q]
    (pi : G →* Q) (sigma : G →* M) (hp : Function.Surjective pi)
    (hk : ∀ g, pi g = 1 → sigma g = 1) : (Set.range sigma).Finite := by
  obtain ⟨tau, ht⟩ := factor_through_surjection pi sigma hp hk
  apply (Set.finite_range tau).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨pi g, ht g⟩

end Quotient

end PaperIIClean.Module13

#print axioms PaperIIClean.Module13.characterSubspace
#print axioms PaperIIClean.Module13.scalar_fixed_zero
#print axioms PaperIIClean.Module13.kernel_eq_characterSubspace
#print axioms PaperIIClean.Module13.commuting_preserves_characterSubspace
#print axioms PaperIIClean.Module13.character_conjugation
#print axioms PaperIIClean.Module13.normal_characterSubspace_stable
#print axioms PaperIIClean.Module13.characterSubspace_mono_subgroup
#print axioms PaperIIClean.Module13.same_quotient_same_action
#print axioms PaperIIClean.Module13.factor_through_surjection
#print axioms PaperIIClean.Module13.finite_image_of_finite_quotient

/-! Modules 57--59: construct the descended action on the actual
linear quotient of the Tate-space model. Geometric realization and
de Rham comparison remain separate obligations (lem:Raynaud-descent,
lem:Y-rankone, lem:Y-HT0). -/
namespace PaperIIClean.Module57
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- A normal cyclotomic eigenspace admits the actual quotient action. -/
def descendedOperator (rho : G → V →ₗ[K] V)
    (H : Subgroup G) (chi : G →* K)
    (hmul : ∀ g h v, rho (g*h) v = rho g (rho h v))
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H) (g : G) :
    (V ⧸ Module13.characterSubspace rho (H : Set G) chi) →ₗ[K]
      (V ⧸ Module13.characterSubspace rho (H : Set G) chi) :=
  Submodule.mapQ _ _ (rho g) (by
    intro v hv
    exact Module13.normal_characterSubspace_stable rho H chi hmul hnormal g v hv)

theorem descendedOperator_mk (rho : G → V →ₗ[K] V)
    (H : Subgroup G) (chi : G →* K)
    (hmul : ∀ g h v, rho (g*h) v = rho g (rho h v))
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H) (g : G) (v : V) :
    descendedOperator rho H chi hmul hnormal g
      (Submodule.Quotient.mk v) = Submodule.Quotient.mk (rho g v) := rfl

theorem descendedOperator_mul (rho : G → V →ₗ[K] V)
    (H : Subgroup G) (chi : G →* K)
    (hmul : ∀ g h v, rho (g*h) v = rho g (rho h v))
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H) (g h : G)
    (x : V ⧸ Module13.characterSubspace rho (H : Set G) chi) :
    descendedOperator rho H chi hmul hnormal (g*h) x =
      descendedOperator rho H chi hmul hnormal g
        (descendedOperator rho H chi hmul hnormal h x) := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [descendedOperator_mk,descendedOperator_mk,descendedOperator_mk,hmul]

theorem descendedOperator_one (rho : G → V →ₗ[K] V)
    (H : Subgroup G) (chi : G →* K)
    (hmul : ∀ g h v, rho (g*h) v = rho g (rho h v))
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hone : ∀ v, rho 1 v = v)
    (x : V ⧸ Module13.characterSubspace rho (H : Set G) chi) :
    descendedOperator rho H chi hmul hnormal 1 x = x := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [descendedOperator_mk,hone]

/-- Commuting RM endomorphisms act on the quotient. -/
def descendedEndomorphism (rho : G → V →ₗ[K] V)
    (H : Subgroup G) (chi : G →* K) (f : V →ₗ[K] V)
    (hc : ∀ h ∈ H, ∀ v, rho h (f v) = f (rho h v)) :
    (V ⧸ Module13.characterSubspace rho (H : Set G) chi) →ₗ[K]
      (V ⧸ Module13.characterSubspace rho (H : Set G) chi) :=
  Submodule.mapQ _ _ f (by
    intro v hv
    exact Module13.commuting_preserves_characterSubspace rho (H : Set G) chi f hc v hv)

theorem descended_commute (rho : G → V →ₗ[K] V)
    (H : Subgroup G) (chi : G →* K)
    (hmul : ∀ g h v, rho (g*h) v = rho g (rho h v))
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (f : V →ₗ[K] V) (hc : ∀ g v, rho g (f v) = f (rho g v))
    (g : G) (x : V ⧸ Module13.characterSubspace rho (H : Set G) chi) :
    descendedOperator rho H chi hmul hnormal g
      (descendedEndomorphism rho H chi f (fun h _ => hc h) x) =
    descendedEndomorphism rho H chi f (fun h _ => hc h)
      (descendedOperator rho H chi hmul hnormal g x) := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (rho g (f v)) = Submodule.Quotient.mk (f (rho g v))
  rw [hc]

/-- Triviality on H descends from the difference lying in the toric space. -/
theorem descended_trivial_on_H (rho : G → V →ₗ[K] V)
    (H : Subgroup G) (chi : G →* K)
    (hmul : ∀ g h v, rho (g*h) v = rho g (rho h v))
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hdiff : ∀ h ∈ H, ∀ v, rho h v - v ∈ Module13.characterSubspace rho (H : Set G) chi)
    (h : G) (hh : h ∈ H)
    (x : V ⧸ Module13.characterSubspace rho (H : Set G) chi) :
    descendedOperator rho H chi hmul hnormal h x = x := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [descendedOperator_mk]
  exact (Submodule.Quotient.eq _).mpr (hdiff h hh v)

end PaperIIClean.Module57

namespace PaperIIClean.Module58
variable {E Y : Type*} [Field E] [AddCommGroup Y] [Module E Y]

/-- A genuine one-dimensional period space admits a linear identification
with its coefficient field, without assuming a chosen generator. -/
theorem period_line_equivalence (h : Module.finrank E Y = 1) :
    Nonempty (E ≃ₗ[E] Y) :=
  (Module.nonempty_linearEquiv_iff_finrank_eq_one).mpr h

/-- Every endomorphism of a one-dimensional period space is a unique scalar. -/
theorem period_scalar_unique (h : Module.finrank E Y = 1) (f : Y →ₗ[E] Y) :
    ∃! c : E, f = c • LinearMap.id :=
  LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h f

end PaperIIClean.Module58
#print axioms PaperIIClean.Module57.descendedOperator
#print axioms PaperIIClean.Module57.descendedOperator_mul
#print axioms PaperIIClean.Module57.descendedOperator_one
#print axioms PaperIIClean.Module57.descended_commute
#print axioms PaperIIClean.Module57.descended_trivial_on_H
#print axioms PaperIIClean.Module58.period_line_equivalence
#print axioms PaperIIClean.Module58.period_scalar_unique

/-! Modules 59--60: the rank-one quotient action is an actual
multiplicative character with values in coefficient units.
Finite image follows from a finite quotient; Hodge--Tate comparison
and the geometric quotient itself are not supplied here. -/
namespace PaperIIClean.Module60
variable {E G Y : Type*} [Field E] [Group G] [AddCommGroup Y] [Module E Y]

def scalar (e : E ≃ₗ[E] Y) (rho : G → Y →ₗ[E] Y) (g : G) : E :=
  e.symm (rho g (e 1))

theorem scalar_action (e : E ≃ₗ[E] Y) (rho : G → Y →ₗ[E] Y) (g : G) (x : E) :
    rho g (e x) = e (scalar e rho g * x) := by
  have hx : e x = x • e 1 := by rw [← map_smul,smul_eq_mul,mul_one]
  calc
    rho g (e x) = rho g (x • e 1) := congrArg (rho g) hx
    _ = x • rho g (e 1) := map_smul (rho g) x (e 1)
    _ = x • e (scalar e rho g) :=
      congrArg (fun z : Y => x • z) (e.apply_symm_apply (rho g (e 1))).symm
    _ = e (scalar e rho g * x) := by rw [← map_smul,smul_eq_mul,mul_comm]

def rankOneCharacter (e : E ≃ₗ[E] Y) (rho : G → Y →ₗ[E] Y)
    (hone : ∀ y, rho 1 y = y) (hmul : ∀ g h y, rho (g*h) y = rho g (rho h y)) :
    G →* E where
  toFun := scalar e rho
  map_one' := by simp [scalar,hone]
  map_mul' g h := by
    apply e.injective
    change e (scalar e rho (g*h)) = e (scalar e rho g * scalar e rho h)
    calc
      _ = rho (g*h) (e 1) := e.apply_symm_apply _
      _ = rho g (rho h (e 1)) := hmul g h (e 1)
      _ = rho g (e (scalar e rho h)) :=
        congrArg (rho g) (e.apply_symm_apply (rho h (e 1))).symm
      _ = _ := scalar_action e rho g _

def rankOneUnitCharacter (e : E ≃ₗ[E] Y) (rho : G → Y →ₗ[E] Y)
    (hone : ∀ y, rho 1 y = y) (hmul : ∀ g h y, rho (g*h) y = rho g (rho h y)) :
    G →* Eˣ :=
  (rankOneCharacter e rho hone hmul).toHomUnits

/-- The unit-valued ordinary quotient character realizes the actual action. -/
theorem unitCharacter_action (e : E ≃ₗ[E] Y) (rho : G → Y →ₗ[E] Y)
    (hone : ∀ y, rho 1 y = y) (hmul : ∀ g h y, rho (g*h) y = rho g (rho h y))
    (g : G) (y : Y) :
    rho g y = (rankOneUnitCharacter e rho hone hmul g : E) • y := by
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [scalar_action,← smul_eq_mul, map_smul]
  rfl

end PaperIIClean.Module60

namespace PaperIIClean.Module59
variable {E G Y Q : Type*} [Field E] [Group G] [Group Q] [Finite Q]
    [AddCommGroup Y] [Module E Y]

/-- The actual rank-one period character has finite image when the action
is trivial on the kernel of the finite Galois quotient. -/
theorem period_character_finite (e : E ≃ₗ[E] Y) (rho : G → Y →ₗ[E] Y)
    (hone : ∀ y, rho 1 y = y) (hmul : ∀ g h y, rho (g*h) y = rho g (rho h y))
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hk : ∀ g, pi g = 1 → ∀ y, rho g y = y) :
    (Set.range (Module60.rankOneUnitCharacter e rho hone hmul)).Finite := by
  apply Module13.finite_image_of_finite_quotient pi _ hp
  intro g hg
  apply Units.ext
  change e.symm (rho g (e 1)) = 1
  rw [hk g hg,e.symm_apply_apply]

end PaperIIClean.Module59
#print axioms PaperIIClean.Module60.rankOneCharacter
#print axioms PaperIIClean.Module60.rankOneUnitCharacter
#print axioms PaperIIClean.Module60.unitCharacter_action
#print axioms PaperIIClean.Module59.period_character_finite

/-! Manuscript lem:Y-rankone and the finite-image component of
lem:Y-HT0. Work with an actual scalar tower and representation;
the geometric period-lattice dimension, induced field action and
finite Galois quotient are explicit inputs. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {F E Y G Q : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup Y] [Module F Y] [Module E Y] [IsScalarTower F E Y]
  [Group G] [Group Q] [Finite Q]

theorem period_rank_one_and_character
    (hd : 0 < Module.finrank F E)
    (hy : Module.finrank F Y = Module.finrank F E)
    (rho : Representation E G Y) (pi : G →* Q)
    (hp : Function.Surjective pi)
    (hk : ∀ g, pi g = 1 → ∀ y, rho g y = y) :
    Module.finrank E Y = 1 ∧
      ∃ chi : G →* Eˣ,
        (∀ g y, rho g y = (chi g : E) • y) ∧
        (Set.range chi).Finite := by
  have h := Module.finrank_mul_finrank F E Y
  rw [hy] at h
  have h' : Module.finrank F E * Module.finrank E Y =
      Module.finrank F E * 1 := by simpa only [mul_one] using h
  have hr : Module.finrank E Y = 1 := Nat.eq_of_mul_eq_mul_left hd h'
  obtain ⟨e⟩ := Module58.period_line_equivalence hr
  have hone : ∀ y : Y, rho 1 y = y := by
    intro y
    rw [map_one]
    rfl
  have hmul : ∀ g h : G, ∀ y : Y, rho (g*h) y = rho g (rho h y) := by
    intro g h y
    rw [map_mul]
    rfl
  let chi := Module60.rankOneUnitCharacter e (fun g => rho g) hone hmul
  refine ⟨hr,chi,?_,?_⟩
  · exact Module60.unitCharacter_action e (fun g => rho g) hone hmul
  · exact Module59.period_character_finite e (fun g => rho g) hone hmul pi hp hk

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.period_rank_one_and_character


/-! Batch D: faithful induced field action on a nonzero period quotient. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {F E Y G Q : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup Y] [Module F Y] [Module E Y] [IsScalarTower F E Y]
  [Group G] [Group Q] [Finite Q]

theorem faithful_period_line
    (hd : 0 < Module.finrank F E)
    (hy : Module.finrank F Y = Module.finrank F E)
    (rho : Representation E G Y) (pi : G →* Q)
    (hp : Function.Surjective pi)
    (hk : ∀ g, pi g = 1 → ∀ y, rho g y = y) :
    Module.finrank E Y = 1 ∧
    (∀ c d : E, (∀ y : Y, c • y = d • y) → c = d) ∧
    ∃ chi : G →* Eˣ, (∀ g y, rho g y = (chi g : E) • y) ∧
      (Set.range chi).Finite := by
  obtain ⟨hr,hchi⟩ := period_rank_one_and_character hd hy rho pi hp hk
  obtain ⟨e⟩ := Module58.period_line_equivalence hr
  refine ⟨hr,?_,hchi⟩
  intro c d h
  have he := h (e 1)
  rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at he
  exact e.injective he

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.faithful_period_line


/-! Identify the actual quotient by the normal cyclotomic eigenspace
with the supplied period space. This is the algebraic comparison
required before the rank-one and ordinary arguments; the supplied
surjective map and its action on the kernel come from Raynaud. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem actual_period_quotient_equivalence
    (rho : G → V →ₗ[K] V) (H : Subgroup G) (chi : G →* K)
    (q : V →ₗ[K] W) (hq : Function.Surjective q)
    (hker : ∀ v, q v = 0 → ∀ h ∈ H, rho h v = chi h • v)
    (hquot : ∀ h ∈ H, ∀ v, q (rho h v) = q v)
    (hnt : ∃ h ∈ H, chi h ≠ 1) :
    Nonempty ((V ⧸ Module13.characterSubspace rho (H : Set G) chi) ≃ₗ[K] W) := by
  have he := Module13.kernel_eq_characterSubspace rho (H : Set G) chi q hker hquot hnt
  have e : Nonempty ((V ⧸ q.ker) ≃ₗ[K] W) := ⟨q.quotKerEquivOfSurjective hq⟩
  rw [he] at e
  exact e

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.actual_period_quotient_equivalence


/-! Priority group C, manuscript #36: upgrade the existing quotient
linear equivalence to an equivariant identification with the supplied
Raynaud period map. Geometric uniformization supplies the map and
its listed hypotheses; the equivariance of the identification is
proved here rather than postulated. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem period_quotient_equivariant
    (rho : G → V →ₗ[K] V) (H : Subgroup G) (chi : G →* K)
    (hmul : ∀ g h v, rho (g*h) v = rho g (rho h v))
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (q : V →ₗ[K] W) (hq : Function.Surjective q)
    (hker : ∀ v, q v = 0 → ∀ h ∈ H, rho h v = chi h • v)
    (hquot : ∀ h ∈ H, ∀ v, q (rho h v) = q v)
    (hnt : ∃ h ∈ H, chi h ≠ 1)
    (sigma : Representation K G W)
    (hqeq : ∀ g v, q (rho g v) = sigma g (q v)) :
    ∃ e : (V ⧸ Module13.characterSubspace rho (H : Set G) chi) ≃ₗ[K] W,
      (∀ v : V, e (Submodule.Quotient.mk v) = q v) ∧
      (∀ g x, e (Module57.descendedOperator rho H chi hmul hnormal g x) =
        sigma g (e x)) := by
  have he := Module13.kernel_eq_characterSubspace rho (H : Set G) chi q hker hquot hnt
  have hE : ∃ e : (V ⧸ q.ker) ≃ₗ[K] W,
      ∀ v : V, e (Submodule.Quotient.mk v) = q v :=
    ⟨q.quotKerEquivOfSurjective hq, fun v => rfl⟩
  rw [he] at hE
  obtain ⟨e,hmk⟩ := hE
  refine ⟨e,hmk,?_⟩
  intro g x
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Module57.descendedOperator_mk,hmk,hmk]
  exact hqeq g v

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.period_quotient_equivariant

/-! Lemmas #36 and #37: independence of the toric subspace under
change of splitting extension, and rank of the labelled scalar
extension of a period line. The actual Galois subgroups, equal
geometric dimensions, and period module must still be identified. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
open scoped TensorProduct
variable {K G V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem character_subspace_independent_of_common_extension
    (rho : G → V →ₗ[K] V) (chi : G → K)
    (H J M : Set G) (hMH : M ⊆ H) (hMJ : M ⊆ J)
    [FiniteDimensional K V]
    (hH : Module.finrank K (Module13.characterSubspace rho H chi) =
      Module.finrank K (Module13.characterSubspace rho M chi))
    (hJ : Module.finrank K (Module13.characterSubspace rho J chi) =
      Module.finrank K (Module13.characterSubspace rho M chi)) :
    Module13.characterSubspace rho H chi = Module13.characterSubspace rho J chi := by
  have eH : Module13.characterSubspace rho H chi = Module13.characterSubspace rho M chi :=
    Submodule.eq_of_le_of_finrank_le
      (Module13.characterSubspace_mono_subgroup rho chi H M hMH) hH.ge
  have eJ : Module13.characterSubspace rho J chi = Module13.characterSubspace rho M chi :=
    Submodule.eq_of_le_of_finrank_le
      (Module13.characterSubspace_mono_subgroup rho chi J M hMJ) hJ.ge
  exact eH.trans eJ.symm

theorem period_line_after_coefficient_extension
    {E L Y : Type*} [Field E] [Field L] [Algebra E L]
    [AddCommGroup Y] [Module E Y] (h : Module.finrank E Y = 1) :
    Module.finrank L (L ⊗[E] Y) = 1 := by
  rw [Module.finrank_baseChange,h]

end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.character_subspace_independent_of_common_extension
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.period_line_after_coefficient_extension


/-! #36: assemble the quotient operators into a genuine Mathlib
representation. In particular the quotient action is constructed
rather than an independently supplied representation. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

def descendedPeriodRepresentation
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H) :
    Representation K G (V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi) := by
  have hm : ∀ g h v, rho (g*h) v = rho g (rho h v) := by
    intro g h v
    rw [map_mul]
    rfl
  have ho : ∀ v, rho 1 v = v := by intro v; rw [map_one]; rfl
  exact
    { toFun := Module57.descendedOperator (fun g => rho g) H chi hm hnormal
      map_one' := by
        apply LinearMap.ext
        intro x
        exact Module57.descendedOperator_one (fun g => rho g) H chi hm hnormal ho x
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro x
        exact Module57.descendedOperator_mul (fun g => rho g) H chi hm hnormal g h x }

theorem descended_period_trivial_on_splitting_subgroup
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hdiff : ∀ h ∈ H, ∀ v, rho h v - v ∈
      Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
    (g : G) (hg : g ∈ H) :
    descendedPeriodRepresentation rho H chi hnormal g = 1 := by
  apply LinearMap.ext
  intro x
  exact Module57.descended_trivial_on_H (fun g => rho g) H chi
    (fun g h v => by rw [map_mul]; rfl) hnormal hdiff g hg x

/-- #37: derive the labelled rank from the dimension comparison
in the scalar tower, without assuming the period rank one first. -/
theorem period_rank_one_all_coefficients
    {F E L Y : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [AddCommGroup Y]
    [Module F Y] [Module E Y] [IsScalarTower F E Y]
    (hd : 0 < Module.finrank F E)
    (hy : Module.finrank F Y = Module.finrank F E) :
    Module.finrank E Y = 1 ∧ Module.finrank L (TensorProduct E L Y) = 1 := by
  have h := Module.finrank_mul_finrank F E Y
  rw [hy] at h
  have h' : Module.finrank F E * Module.finrank E Y =
      Module.finrank F E * 1 := by simpa only [mul_one] using h
  have hr : Module.finrank E Y = 1 := Nat.eq_of_mul_eq_mul_left hd h'
  exact ⟨hr,period_line_after_coefficient_extension hr⟩

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.descendedPeriodRepresentation
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.descended_period_trivial_on_splitting_subgroup
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.period_rank_one_all_coefficients


/-! #36: construct the induced commuting endomorphism on the actual
quotient by the cyclotomic eigenspace, as used for real multiplication.
The geometric action on the Tate module remains to be identified. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

def periodQuotientEndomorphism
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (f : V →ₗ[K] V) (hf : ∀ g v, rho g (f v) = f (rho g v)) :
    (V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi) →ₗ[K]
      (V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi) :=
  Submodule.mapQ _ _ f (by
    intro v hv
    exact Module13.commuting_preserves_characterSubspace
      (fun g => rho g) (H : Set G) chi f (fun h _ v => hf h v) v hv)

theorem periodQuotientEndomorphism_mk
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (f : V →ₗ[K] V) (hf : ∀ g v, rho g (f v) = f (rho g v)) (v : V) :
    periodQuotientEndomorphism rho H chi f hf (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (f v) := rfl

theorem periodQuotientEndomorphism_commutes
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (f : V →ₗ[K] V) (hf : ∀ g v, rho g (f v) = f (rho g v))
    (g : G) (x : V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi) :
    descendedPeriodRepresentation rho H chi hnormal g
      (periodQuotientEndomorphism rho H chi f hf x) =
    periodQuotientEndomorphism rho H chi f hf
      (descendedPeriodRepresentation rho H chi hnormal g x) := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (rho g (f v)) =
    Submodule.Quotient.mk (f (rho g v))
  rw [hf]

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.periodQuotientEndomorphism
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.periodQuotientEndomorphism_mk
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.periodQuotientEndomorphism_commutes
