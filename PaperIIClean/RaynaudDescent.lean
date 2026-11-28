import Mathlib.Tactic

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

variable {G Q M : Type*} [Group G] [Group Q] [Group M]

/-- Killing the kernel of a quotient makes the action constant on fibers. -/
theorem same_quotient_same_action (pi : G →* Q) (sigma : G →* M)
    (hk : ∀ g, pi g = 1 → sigma g = 1)
    (g h : G) (he : pi g = pi h) : sigma g = sigma h := by
  have hp : pi (g*h⁻¹) = 1 := by
    simp [he]
  have hs := hk (g*h⁻¹) hp
  rw [map_mul, map_inv] at hs
  calc
    sigma g = (sigma g * (sigma h)⁻¹) * sigma h := by group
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
