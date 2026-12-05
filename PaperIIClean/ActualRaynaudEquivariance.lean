import PaperIIClean.CanonicalRaynaudIntegration
import PaperIIClean.ActualCyclotomicTorus

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.RaynaudNaturality
open scoped TensorProduct

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
noncomputable section
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 200000

section FixedPeriods
variable {T A : Type*} [AddCommGroup T] [AddCommGroup A]

/-- The actual lattice action fixes every quotient when it fixes the
period lattice pointwise. This is a consequence of rationality of the
lattice in the split uniformization, not an assumption about the Tate quotient. -/
theorem fixed_lattice_periodAction (Y : AddSubgroup T) (f : T →+ T)
    (hf : ∀ y ∈ Y, f y ∈ Y) (hfix : ∀ y ∈ Y, f y = y)
    (n : ℕ) (z : Y ⧸ Module56.multiples Y n) :
    periodAction Y f hf n z = z := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (Module56.multiples Y n) z
  change ((latticeAction Y f hf y : Y) : Y ⧸ Module56.multiples Y n) =
    (y : Y ⧸ Module56.multiples Y n)
  have h : latticeAction Y f hf y = y := Subtype.ext (hfix y y.property)
  rw [h]

/-- Reuse the finite-level naturality theorem to prove the fixed-period
identity at the inverse limit. -/
theorem fixed_lattice_integral_period (q : T →+ A) (Y : AddSubgroup T)
    (hk : ∀ t, q t = 0 ↔ t ∈ Y) (hs : Function.Surjective q)
    (f : T →+ T) (g : A →+ A) (hfix : ∀ y ∈ Y, f y = y)
    (hc : ∀ t, q (f t) = g (q t)) (p : ℕ)
    (x : Module88.TateGroup A p) :
    Module88.periodMap q Y hk hs p (Module88.tateMap g p x) =
      Module88.periodMap q Y hk hs p x := by
  let hf : ∀ y ∈ Y, f y ∈ Y := fun y hy => (hfix y hy).symm ▸ hy
  apply Subtype.ext
  funext n
  change (Module88.periodMap q Y hk hs p (tateAction g p x)).val n =
    (Module88.periodMap q Y hk hs p x).val n
  rw [periodMap_natural_at_level q Y hk hs f g hf hc p x n]
  exact fixed_lattice_periodAction Y f hf hfix _ _

variable (p : ℕ) [Fact (Nat.Prime p)]

def canonicalPeriodLinearMap (q : T →+ A) (Y : AddSubgroup T)
    (hk : ∀ t, q t = 0 ↔ t ∈ Y) (hs : Function.Surjective q) :
    letI := canonicalTateModule p A
    letI := canonicalPeriodModule p Y
    Module88.TateGroup A p →ₗ[ℤ_[p]] Module88.PeriodCompletion Y p := by
  letI := canonicalTateModule p A
  letI := canonicalPeriodModule p Y
  exact { Module88.periodMap q Y hk hs p with
    map_smul' := canonicalPeriodMap_smul p q Y hk hs }

theorem fixed_lattice_rational_period (q : T →+ A) (Y : AddSubgroup T)
    (hk : ∀ t, q t = 0 ↔ t ∈ Y) (hs : Function.Surjective q)
    (f : T →+ T) (g : A →+ A) (hfix : ∀ y ∈ Y, f y = y)
    (hc : ∀ t, q (f t) = g (q t)) :
    letI := canonicalTateModule p A
    letI := canonicalPeriodModule p Y
    ((canonicalPeriodLinearMap p q Y hk hs).baseChange ℚ_[p]).comp
      (canonicalRationalMap p g) =
      (canonicalPeriodLinearMap p q Y hk hs).baseChange ℚ_[p] := by
  letI := canonicalTateModule p A
  letI := canonicalPeriodModule p Y
  have h : (canonicalPeriodLinearMap p q Y hk hs).comp (canonicalIntegralMap p g) =
      canonicalPeriodLinearMap p q Y hk hs := by
    apply LinearMap.ext
    intro x
    exact fixed_lattice_integral_period q Y hk hs f g hfix hc p x
  change ((canonicalPeriodLinearMap p q Y hk hs).baseChange ℚ_[p]).comp
    ((canonicalIntegralMap p g).baseChange ℚ_[p]) = _
  rw [← LinearMap.baseChange_comp, h]

end FixedPeriods

section TorusPoints
variable {L M : Type} [Field L] [Field M] [Algebra L M]
  (T : GroupOverRing L)

/-- Precomposition by the actual automorphism of the geometric point
source, now over the splitting field L itself. -/
def torusGaloisPoints (g : M ≃ₐ[L] M) :
    GeometricPoints (M := M) T →+ GeometricPoints (M := M) T where
  toFun x := Additive.ofMul (galoisPointSource g ≫ x.toMul)
  map_zero' := by
    change galoisPointSource g ≫ (1 : PointSource (K := L) (M := M) ⟶ T.X) = 1
    exact MonObj.comp_one _
  map_add' x y := by
    change galoisPointSource g ≫ (x.toMul * y.toMul) =
      (galoisPointSource g ≫ x.toMul) * (galoisPointSource g ≫ y.toMul)
    exact MonObj.comp_mul _ _ _

/-- The split torus coordinate comparison uses the actual natural
functor-of-points isomorphism in splitCoordinates. The global sections
of the geometric point Spec M are identified with M by GammaSpecIso. -/
theorem split_torus_torsion_character
    (d : ℕ) (hT : splitCoordinates d T)
    (p : ℕ) [Fact (Nat.Prime p)] [∀ n, HasEnoughRootsOfUnity M (p^n)]
    (g : M ≃ₐ[L] M) (n : ℕ) (t : GeometricPoints (M := M) T)
    (ht : p^n • t = 0) :
    torusGaloisPoints T g t =
      ((cyclotomicCharacter M p g.toRingEquiv).val.toZModPow n).val • t := by
  obtain ⟨e, he⟩ := hT
  let S := PointSource (K := L) (M := M)
  let c := (Scheme.ΓSpecIso (CommRingCat.of M)).hom
  let r := ((cyclotomicCharacter M p g.toRingEquiv).val.toZModPow n).val
  change Additive.ofMul (galoisPointSource g ≫ t.toMul) = r • t
  apply Additive.toMul.injective
  change galoisPointSource g ≫ t.toMul = t.toMul ^ r
  apply (e S).injective
  funext i
  apply Units.ext
  apply (ConcreteCategory.bijective_of_isIso (C := CommRingCat) c).1
  let v := (e S t.toMul i).val
  have hpow : (c v)^(p^n) = 1 := by
    have h := congrArg (fun x : GeometricPoints (M := M) T =>
      c ((e S x.toMul i).val)) ht
    change c ((e S (t.toMul ^ (p^n)) i).val) = c ((e S 1 i).val) at h
    simpa only [map_pow, map_one, Pi.pow_apply, Pi.one_apply,
      Units.val_pow_eq_pow_val, Units.val_one] using h
  have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g.toRingHom)
  have hnv := congrArg (fun f : Γ(Spec (CommRingCat.of M), ⊤) ⟶ CommRingCat.of M => f v) hn
  change c ((Spec.map (CommRingCat.ofHom g.toRingHom)).appTop v) = g (c v) at hnv
  rw [he S S (galoisPointSource g) t.toMul i]
  change c ((Spec.map (CommRingCat.ofHom g.toRingHom)).appTop v) =
    c ((e S (t.toMul ^ r) i).val)
  rw [hnv]
  simp only [map_pow, Pi.pow_apply, Units.val_pow_eq_pow_val]
  exact cyclotomicCharacter.spec p g.toRingEquiv (c v) hpow

end TorusPoints

section ScalarComparison
variable (p : ℕ) [Fact (Nat.Prime p)]
variable {A : Type*} [AddCommGroup A]

/-- A finite-level scalar formula on every torsion subgroup is enough
to determine the canonical integral and rational Tate action. -/
theorem canonical_integral_scalar_of_levels (f : A →+ A) (a : ℤ_[p])
    (hf : ∀ n (x : A), p^n • x = 0 → f x = (a.toZModPow n).val • x) :
    letI := canonicalTateModule p A
    canonicalIntegralMap p f = a • LinearMap.id := by
  letI := canonicalTateModule p A
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  letI : Module (ZMod (p^n)) (Module56.torsion A (p^n)) :=
    AddCommGroup.zmodModule (by
      intro y
      apply Subtype.ext
      exact y.property)
  change Module56.torsionMap f (p^n) (x.val n) = (a.toZModPow n) • x.val n
  rw [← ZMod.natCast_zmod_val (a.toZModPow n), Nat.cast_smul_eq_nsmul]
  apply Subtype.ext
  exact hf n (x.val n : A) (x.val n).property

theorem canonical_rational_scalar_of_levels (f : A →+ A) (a : ℤ_[p])
    (hf : ∀ n (x : A), p^n • x = 0 → f x = (a.toZModPow n).val • x) :
    letI := canonicalTateModule p A
    canonicalRationalMap p f = (a : ℚ_[p]) • LinearMap.id := by
  letI := canonicalTateModule p A
  change (canonicalIntegralMap p f).baseChange ℚ_[p] = _
  rw [canonical_integral_scalar_of_levels p f a hf, LinearMap.baseChange_smul,
    LinearMap.baseChange_id]
  rfl

end ScalarComparison

section ActualTorus
variable {L M : Type} [Field L] [Field M] [Algebra L M]
  (T : GroupOverRing L) (d : ℕ) (hT : splitCoordinates d T)
  (p : ℕ) [Fact (Nat.Prime p)] [∀ n, HasEnoughRootsOfUnity M (p^n)]
  (g : M ≃ₐ[L] M)

/-- The geometric action on the actual split torus is the actual
cyclotomic character on its rational Tate module. -/
include hT in
theorem actual_split_torus_cyclotomic :
    letI := canonicalTateModule p (GeometricPoints (M := M) T)
    canonicalRationalMap p (torusGaloisPoints T g) =
      ((cyclotomicCharacter M p g.toRingEquiv).val : ℚ_[p]) • LinearMap.id := by
  exact canonical_rational_scalar_of_levels p (torusGaloisPoints T g)
    (cyclotomicCharacter M p g.toRingEquiv).val
    (split_torus_torsion_character T d hT p g)

end ActualTorus
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36

#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.fixed_lattice_periodAction
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.fixed_lattice_integral_period
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalPeriodLinearMap
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.fixed_lattice_rational_period
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.torusGaloisPoints
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.split_torus_torsion_character
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonical_integral_scalar_of_levels
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonical_rational_scalar_of_levels
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actual_split_torus_cyclotomic
