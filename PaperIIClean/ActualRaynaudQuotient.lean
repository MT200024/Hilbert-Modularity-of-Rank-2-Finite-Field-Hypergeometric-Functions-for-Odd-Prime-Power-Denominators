import PaperIIClean.RaynaudDescent
import PaperIIClean.Focused34ToricFactor
import PaperIIClean.LocalOrdinaryAlgebra
import PaperIIClean.CompletionDegreeBound
import Mathlib

/-! Reused from Paper I, HilbertModularity/NumberTheory/CyclotomicPadic.lean,
commit 30039f342690da7b4a9c34295105beee8eaee81e (assembled by AxiomProver).
The four polynomial proofs below are retained verbatim apart from the
namespace and ordinary section wrapper. Both projects pin Mathlib
5ed2965256430c3649e86755f9576b54eca72435.
Only the self-contained polynomial portion is ported; no admission or
geometric literature dependency from Paper I is imported. -/
noncomputable section
namespace Polynomial.PaperIReuse

variable (p : ℕ) [Fact p.Prime]

/-- The prime-power cyclotomic polynomial shifted by one is Eisenstein over `Z_p`. -/
theorem cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt_padic (k : ℕ) :
    ((cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (X + 1)).IsEisensteinAt
      (IsLocalRing.maximalIdeal ℤ_[p]) := by
  have hm : ((cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (X + 1)).Monic := by
    simpa using (cyclotomic.monic (p ^ (k + 1)) ℤ_[p]).comp_X_add_C 1
  refine hm.isEisensteinAt_of_mem_of_notMem (Ideal.IsMaximal.ne_top (inferInstance : (IsLocalRing.maximalIdeal ℤ_[p]).IsMaximal)) ?_ ?_
  · have hw := (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p k).isWeaklyEisensteinAt.map
      (Int.castRingHom ℤ_[p])
    simp only [map_comp, map_cyclotomic, Polynomial.map_add, map_X, Polynomial.map_one,
      Ideal.map_span, Set.image_singleton, map_natCast] at hw
    rw [← PadicInt.maximalIdeal_eq_span_p] at hw
    intro n hn
    exact hw.mem hn
  · rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
      eval_one_cyclotomic_prime_pow, PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
    have : (p : ℤ_[p]) ∣ 1 := by
      apply (mul_dvd_mul_iff_left hp0).mp
      simpa only [pow_two, mul_one] using h
    exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one this)

/-- The prime cyclotomic polynomial shifted by one is Eisenstein over `Z_p`. -/
theorem cyclotomic_comp_X_add_one_isEisensteinAt_padic :
    ((cyclotomic p ℤ_[p]).comp (X + 1)).IsEisensteinAt
      (IsLocalRing.maximalIdeal ℤ_[p]) := by
  simpa only [Nat.zero_add, pow_one] using
    cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt_padic p 0

/-- The prime-power cyclotomic polynomial is irreducible over the `p`-adic numbers. -/
theorem cyclotomic_prime_pow_irreducible_padic (k : ℕ) :
    Irreducible (cyclotomic (p ^ (k + 1)) ℚ_[p]) := by
  have hm : ((cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (X + 1)).Monic := by
    simpa using (cyclotomic.monic (p ^ (k + 1)) ℤ_[p]).comp_X_add_C 1
  have hd : 0 < ((cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (X + 1)).natDegree := by
    rw [natDegree_comp, show (X + 1 : ℤ_[p][X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one, natDegree_cyclotomic]
    exact Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  have hi := (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt_padic p k).irreducible
    (inferInstance : (IsLocalRing.maximalIdeal ℤ_[p]).IsPrime) hm.isPrimitive hd
  have hq := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).mp hi
  simp only [map_comp, map_cyclotomic, Polynomial.map_add, map_X, Polynomial.map_one] at hq
  apply (MulEquiv.irreducible_iff (f := (taylorEquiv (1 : ℚ_[p])).toMulEquiv)).mp
  change Irreducible (taylor (1 : ℚ_[p]) (cyclotomic (p ^ (k + 1)) ℚ_[p]))
  rw [taylor_apply, C_1]
  exact hq

/-- The prime cyclotomic polynomial is irreducible over the `p`-adic numbers. -/
theorem cyclotomic_irreducible_padic : Irreducible (cyclotomic p ℚ_[p]) := by
  simpa only [Nat.zero_add, pow_one] using cyclotomic_prime_pow_irreducible_padic p 0

end Polynomial.PaperIReuse

end

/-! #36 and #38: make the finite quotient of the constructed Raynaud
period representation explicit. This is a conditional algebraic
consequence of the actual Tate filtration; no de Rham or automorphy
assertion is smuggled in as a predicate. The precise geometric inputs
and remaining Skinner–Wiles obligations are recorded separately. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {K G Q V : Type*} [Field K] [Group G] [Group Q]
  [AddCommGroup V] [Module K V]

theorem descended_period_factors_through_finite_quotient
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hdiff : ∀ h ∈ H, ∀ v, rho h v - v ∈
      Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hker : ∀ g, pi g = 1 → g ∈ H) :
    ∃ tau : Q →* Module.End K
      (V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi),
      ∀ g, tau (pi g) = descendedPeriodRepresentation rho H chi hnormal g := by
  apply Module13.factor_through_surjection pi (descendedPeriodRepresentation rho H chi hnormal) hp
  intro g hg
  exact descended_period_trivial_on_splitting_subgroup rho H chi hnormal hdiff g (hker g hg)

theorem descended_period_finite_image
    [Finite Q] (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hdiff : ∀ h ∈ H, ∀ v, rho h v - v ∈
      Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hker : ∀ g, pi g = 1 → g ∈ H) :
    (Set.range (descendedPeriodRepresentation rho H chi hnormal)).Finite := by
  exact Module13.finite_image_of_finite_quotient pi (descendedPeriodRepresentation rho H chi hnormal) hp
    (fun g hg => descended_period_trivial_on_splitting_subgroup rho H chi hnormal hdiff g (hker g hg))

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.descended_period_factors_through_finite_quotient
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.descended_period_finite_image


/-! Focused manuscript #36, lem:Raynaud-descent, lines 2667--2700.
The exact split Raynaud period map supplies its kernel character
and the trivial action on the period lattice. The ambient quotient
action and stability are derived, not assumed. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
noncomputable section
variable {K G Q V W : Type*} [Field K] [Group G] [Group Q]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The difference under the splitting subgroup lands in the
character subspace, as a consequence of the actual period map. -/
theorem period_difference_mem_characterSubspace
    (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (q : V →ₗ[K] W)
    (hker : ∀ v, q v = 0 → ∀ h ∈ H, rho h v = chi h • v)
    (hquot : ∀ h ∈ H, ∀ v, q (rho h v) = q v)
    (h : G) (hh : h ∈ H) (v : V) :
    rho h v - v ∈ Module13.characterSubspace (fun g => rho g) (H : Set G) chi := by
  change ∀ g ∈ H, rho g (rho h v - v) = chi g • (rho h v - v)
  apply hker
  rw [map_sub, hquot h hh v, sub_self]

/-- The exact Raynaud map identifies the toric subspace intrinsically.
Every ambient Galois operator and every commuting algebraic
endomorphism preserves the kernel, and the constructed quotient
representation factors through the specified finite Galois quotient.
No ambient action on the period space is assumed. -/
theorem raynaud_descent_from_exact_period_map
    [Finite Q] (rho : Representation K G V) (H : Subgroup G) (chi : G →* K)
    (q : V →ₗ[K] W) (hq : Function.Surjective q)
    (hker : ∀ v, q v = 0 → ∀ h ∈ H, rho h v = chi h • v)
    (hquot : ∀ h ∈ H, ∀ v, q (rho h v) = q v)
    (hnt : ∃ h ∈ H, chi h ≠ 1)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hpi : ∀ g, pi g = 1 → g ∈ H) :
    q.ker = Module13.characterSubspace (fun g => rho g) (H : Set G) chi ∧
    (∀ g v, v ∈ q.ker → rho g v ∈ q.ker) ∧
    (∀ (f : V →ₗ[K] V), (∀ g v, rho g (f v) = f (rho g v)) →
      ∀ v, v ∈ q.ker → f v ∈ q.ker) ∧
    Nonempty ((V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
      ≃ₗ[K] W) ∧
    (∀ h ∈ H, descendedPeriodRepresentation rho H chi hnormal h = 1) ∧
    (∃ tau : Q →* Module.End K
      (V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi),
      ∀ g, tau (pi g) = descendedPeriodRepresentation rho H chi hnormal g) ∧
    (Set.range (descendedPeriodRepresentation rho H chi hnormal)).Finite := by
  have he := Module13.kernel_eq_characterSubspace (fun g => rho g)
    (H : Set G) chi q hker hquot hnt
  have hm : ∀ g h v, rho (g*h) v = rho g (rho h v) := by
    intro g h v
    rw [map_mul]
    rfl
  have hd := period_difference_mem_characterSubspace rho H chi q hker hquot
  refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g v hv
    rw [he] at hv ⊢
    exact Module13.normal_characterSubspace_stable (fun g => rho g) H chi hm hnormal g v hv
  · intro f hf v hv
    rw [he] at hv ⊢
    exact Module13.commuting_preserves_characterSubspace
      (fun g => rho g) (H : Set G) chi f (fun h _ v => hf h v) v hv
  · exact actual_period_quotient_equivalence (fun g => rho g) H chi q hq hker hquot hnt
  · intro h hh
    exact descended_period_trivial_on_splitting_subgroup rho H chi hnormal hd h hh
  · exact descended_period_factors_through_finite_quotient rho H chi hnormal hd pi hp hpi
  · exact descended_period_finite_image rho H chi hnormal hd pi hp hpi

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.period_difference_mem_characterSubspace
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.raynaud_descent_from_exact_period_map


/-! Focus #36: geometric points and the actual integral Tate and
period completions, cyclotomic nontriviality on actual fixing
subgroups, and a unital RM ring action on the descended quotient.
The analytic uniformization and comparison after rationalization
are explicit geometric literature inputs, not admitted theorems. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open PaperIIClean.Manuscript.ToricFactor.Focus34
noncomputable section
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 2048

/-- The group of points of a commutative group scheme over an actual
extension field, in additive notation. -/
abbrev GeometricPoints {K M : Type u} [Field K] [Field M] [Algebra K M]
    (A : GroupOverRing K) :=
  Additive ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M)))) ⟶ A.X)

/-- Input of split analytic Raynaud uniformization on geometric points.
The lattice and all finite-level torsion groups belong to these
actual groups. The geometric point quotient is an external input;
the integral exact sequence is a previously proved theorem. -/
structure UniformizationPoints {K M : Type u} [Field K] [Field M] [Algebra K M]
    (B : AbelianVarietyData K) (L : IntermediateField K M) (p : ℕ) where
  torus : GroupOverRing L
  split : splitCoordinates B.dim torus
  lattice : AddSubgroup (GeometricPoints (M := M) torus)
  latticeBasis : Module.Basis (Fin B.dim) ℤ lattice
  quotient : GeometricPoints (M := M) torus →+ GeometricPoints (M := M) B.G
  quotientSurj : Function.Surjective quotient
  quotientKer : ∀ t, quotient t = 0 ↔ t ∈ lattice
  latticeFree : ∀ n y, y ∈ lattice → p^n • y = 0 → y = 0
  torusDivisible : ∀ t : GeometricPoints (M := M) torus,
    ∃ s : GeometricPoints (M := M) torus, p • s = t
  latticeRoots : ∀ n (y : GeometricPoints (M := M) torus),
    y ∈ lattice → ∃ t : GeometricPoints (M := M) torus, p^n • t = y

theorem actual_integral_raynaud_exact
    {K M : Type u} [Field K] [Field M] [Algebra K M]
    {B : AbelianVarietyData K} {L : IntermediateField K M} {p : ℕ}
    (U : UniformizationPoints B L p) :
    Function.Injective (Module88.tateMap U.quotient p) ∧
      (∀ y, Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p y = 0 ↔
        ∃ x, Module88.tateMap U.quotient p x = y) ∧
      Function.Surjective
        (Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p) :=
  Module88.integral_period_sequence U.quotient U.lattice U.quotientKer
    U.quotientSurj p U.latticeFree U.torusDivisible U.latticeRoots

section Cyclotomic
variable {F K M : Type u} [Field F] [Field K] [Field M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M]
  [IsGalois K M]

/-- The local cyclotomic degree input is on the actual root-generated
subfields of the common algebraic closure. If the character is one,
it fixes each of the compatible primitive roots. -/
structure CyclotomicTower (p : ℕ) (chi : (M ≃ₐ[K] M) →* F) where
  roots : ℕ → M
  primitive : ∀ n, IsPrimitiveRoot (roots n) (p^(n+1))
  degree : ∀ n, Module.finrank F (IntermediateField.adjoin F ({roots n} : Set M)) =
    p^n * (p-1)
  fixesRoots : ∀ g, chi g = 1 → ∀ n, g (roots n) = roots n

/-- Elementary growth of the actual prime-power local degree. -/
theorem cyclotomic_degree_unbounded (p : ℕ) (hp : 2 ≤ p) (d : ℕ) :
    ∃ n : ℕ, d < p^n * (p-1) := by
  have h : ∀ n : ℕ, n+1 ≤ p^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hh : (n+1)*2 ≤ p^n*p := Nat.mul_le_mul ih hp
      omega
  have hp' : 1 ≤ p-1 := by omega
  refine ⟨d,?_⟩
  have hd : d < p^d := Nat.lt_of_succ_le (h d)
  have hunit : p^d = p^d * 1 := (Nat.mul_one (p^d)).symm
  have hmul : p^d * 1 ≤ p^d * (p-1) := Nat.mul_le_mul_left (p^d) hp'
  exact lt_of_lt_of_le hd (le_trans (le_of_eq hunit) hmul)

/-- If the cyclotomic character vanished on G_L, every root would
belong to L by the infinite Galois correspondence. Its generated
F-subfield would then have degree at most [L:F], contradicting growth.
This does not assume a nontrivial element of the splitting subgroup. -/
theorem cyclotomic_nontrivial_on_fixingSubgroup
    {p : ℕ} (hp : 2 ≤ p) {chi : (M ≃ₐ[K] M) →* F}
    (C : CyclotomicTower p chi) (L : IntermediateField K M)
    [FiniteDimensional F L] :
    ∃ g ∈ L.fixingSubgroup, chi g ≠ 1 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨n,hn⟩ := cyclotomic_degree_unbounded p hp (Module.finrank F L)
  have hz : C.roots n ∈ IntermediateField.fixedField L.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    exact C.fixesRoots g (h g hg) n
  rw [InfiniteGalois.fixedField_fixingSubgroup L] at hz
  have hle : IntermediateField.adjoin F ({C.roots n} : Set M) ≤ L.restrictScalars F :=
    IntermediateField.adjoin_le_iff.mpr (by
      intro x hx
      have he : x = C.roots n := Set.mem_singleton_iff.mp hx
      subst x
      exact hz)
  have hd : Module.finrank F (IntermediateField.adjoin F ({C.roots n} : Set M)) ≤
      Module.finrank F L :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hle).toLinearMap)
      (IntermediateField.inclusion hle).injective
  rw [C.degree n] at hd
  exact (not_lt_of_ge hd) hn

end Cyclotomic

section RingAction
variable {F E G V : Type*} [Field F] [Field E] [Group G]
  [AddCommGroup V] [Module F V]

/-- Induce the whole field action on the intrinsic quotient, not
just separate commuting endomorphisms. The input is the original
RM action on V and its commutation with the Galois representation. -/
def descendedRM (rho : Representation F G V) (H : Subgroup G) (chi : G →* F)
    (rm : E →+* Module.End F V)
    (hc : ∀ a g v, rho g (rm a v) = rm a (rho g v)) :
    E →+* Module.End F
      (V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi) where
  toFun a := periodQuotientEndomorphism rho H chi (rm a) (hc a)
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (rm 0 v) = 0
    rw [map_zero, LinearMap.zero_apply]
    rfl
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (rm 1 v) = Submodule.Quotient.mk v
    rw [map_one]
    rfl
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    let S := Module13.characterSubspace (fun g => rho g) (H : Set G) chi
    change S.mkQ (rm (a+b) v) = S.mkQ (rm a v) + S.mkQ (rm b v)
    rw [map_add, LinearMap.add_apply, map_add]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (rm (a*b) v) =
      Submodule.Quotient.mk (rm a (rm b v))
    rw [map_mul]
    rfl

theorem descendedRM_equivariant
    (rho : Representation F G V) (H : Subgroup G) (chi : G →* F)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (rm : E →+* Module.End F V)
    (hc : ∀ a g v, rho g (rm a v) = rm a (rho g v))
    (a : E) (g : G)
    (x : V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi) :
    descendedPeriodRepresentation rho H chi hnormal g (descendedRM rho H chi rm hc a x) =
      descendedRM rho H chi rm hc a (descendedPeriodRepresentation rho H chi hnormal g x) :=
  periodQuotientEndomorphism_commutes rho H chi hnormal (rm a) (hc a) g x

end RingAction

section CommonExtension
variable {F K M V : Type*} [Field F] [Field K] [Field M] [Algebra K M]
  [IsGalois K M] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The rational split Raynaud comparison on the actual subgroup
fixing L. This is the literature input on the rational Tate module,
whose geometric and integral precursor is UniformizationPoints.
It specifies the period map and toric kernel, not descended actions. -/
structure SplitPeriodComparison
    (rho : Representation F (M ≃ₐ[K] M) V) (chi : (M ≃ₐ[K] M) →* F)
    (L : IntermediateField K M) (d : ℕ) where
  W : Type*
  [instAdd : AddCommGroup W]
  [instModule : Module F W]
  q : V →ₗ[F] W
  surj : Function.Surjective q
  kernelChar : ∀ v, q v = 0 → ∀ h ∈ L.fixingSubgroup, rho h v = chi h • v
  quotientTrivial : ∀ h ∈ L.fixingSubgroup, ∀ v, q (rho h v) = q v
  kernelRank : Module.finrank F q.ker = d

attribute [instance] SplitPeriodComparison.instAdd SplitPeriodComparison.instModule

/-- Apply the previously verified intrinsic kernel argument over
the actual compositum of the two fields. The equal dimensions are
those of the toric kernels, not assumed equality of the subspaces. -/
theorem independent_actual_compositum
    (rho : Representation F (M ≃ₐ[K] M) V) (chi : (M ≃ₐ[K] M) →* F)
    (L J : IntermediateField K M) (d : ℕ)
    (A : SplitPeriodComparison rho chi L d)
    (B : SplitPeriodComparison rho chi J d)
    (C : SplitPeriodComparison rho chi (L ⊔ J) d)
    (hL : ∃ g ∈ L.fixingSubgroup, chi g ≠ 1)
    (hJ : ∃ g ∈ J.fixingSubgroup, chi g ≠ 1)
    (hC : ∃ g ∈ (L ⊔ J).fixingSubgroup, chi g ≠ 1) :
    A.q.ker = B.q.ker := by
  have eA := Module13.kernel_eq_characterSubspace (fun g => rho g)
    (L.fixingSubgroup : Set (M ≃ₐ[K] M)) chi A.q A.kernelChar A.quotientTrivial hL
  have eB := Module13.kernel_eq_characterSubspace (fun g => rho g)
    (J.fixingSubgroup : Set (M ≃ₐ[K] M)) chi B.q B.kernelChar B.quotientTrivial hJ
  have eC := Module13.kernel_eq_characterSubspace (fun g => rho g)
    ((L ⊔ J).fixingSubgroup : Set (M ≃ₐ[K] M)) chi C.q C.kernelChar C.quotientTrivial hC
  have hA : Module.finrank F
      (Module13.characterSubspace (fun g => rho g) (L.fixingSubgroup : Set _) chi) =
      Module.finrank F
      (Module13.characterSubspace (fun g => rho g) ((L ⊔ J).fixingSubgroup : Set _) chi) := by
    rw [← eA, ← eC, A.kernelRank, C.kernelRank]
  have hB : Module.finrank F
      (Module13.characterSubspace (fun g => rho g) (J.fixingSubgroup : Set _) chi) =
      Module.finrank F
      (Module13.characterSubspace (fun g => rho g) ((L ⊔ J).fixingSubgroup : Set _) chi) := by
    rw [← eB, ← eC, B.kernelRank, C.kernelRank]
  rw [eA,eB]
  exact character_subspace_independent_of_common_extension (fun g => rho g) chi
    (L.fixingSubgroup : Set _) (J.fixingSubgroup : Set _) ((L ⊔ J).fixingSubgroup : Set _)
    (IntermediateField.fixingSubgroup_antitone le_sup_left)
    (IntermediateField.fixingSubgroup_antitone le_sup_right) hA hB

/-- The quotient is the actual finite Galois group of a splitting
extension, using Mathlib restriction and its kernel. -/
theorem actual_galois_period_descent
    (rho : Representation F (M ≃ₐ[K] M) V) (chi : (M ≃ₐ[K] M) →* F)
    (L : IntermediateField K M) [FiniteDimensional K L] [IsGalois K L]
    (d : ℕ) (A : SplitPeriodComparison rho chi L d)
    (hnt : ∃ g ∈ L.fixingSubgroup, chi g ≠ 1)
    (hnormal : ∀ g h : M ≃ₐ[K] M, h ∈ L.fixingSubgroup → g⁻¹*h*g ∈ L.fixingSubgroup) :
    A.q.ker = Module13.characterSubspace (fun g => rho g)
      (L.fixingSubgroup : Set (M ≃ₐ[K] M)) chi ∧
    (∀ g v, v ∈ A.q.ker → rho g v ∈ A.q.ker) ∧
    (∀ (f : V →ₗ[F] V), (∀ g v, rho g (f v) = f (rho g v)) →
      ∀ v, v ∈ A.q.ker → f v ∈ A.q.ker) ∧
    Nonempty ((V ⧸ Module13.characterSubspace (fun g => rho g)
      (L.fixingSubgroup : Set (M ≃ₐ[K] M)) chi) ≃ₗ[F] A.W) ∧
    (∀ h ∈ L.fixingSubgroup, descendedPeriodRepresentation rho L.fixingSubgroup chi hnormal h = 1) ∧
    (Set.range (descendedPeriodRepresentation rho L.fixingSubgroup chi hnormal)).Finite := by
  let pi : (M ≃ₐ[K] M) →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  have hp : Function.Surjective pi := AlgEquiv.restrictNormalHom_surjective M
  have hk : ∀ g, pi g = 1 → g ∈ L.fixingSubgroup := by
    intro g hg
    have hh : g ∈ pi.ker := hg
    change g ∈ (AlgEquiv.restrictNormalHom L).ker at hh
    rw [L.restrictNormalHom_ker] at hh
    exact hh
  obtain ⟨h1,h2,h3,h4,h5,_,h7⟩ :=
    raynaud_descent_from_exact_period_map rho L.fixingSubgroup chi A.q A.surj
      A.kernelChar A.quotientTrivial hnt hnormal pi hp hk
  exact ⟨h1,h2,h3,h4,h5,h7⟩

end CommonExtension
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actual_integral_raynaud_exact
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.cyclotomic_nontrivial_on_fixingSubgroup
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.descendedRM
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.descendedRM_equivariant
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.independent_actual_compositum
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actual_galois_period_descent


/-! Rationalization of the *actual* integral Tate sequence. The
integral module structures and linearity of the integral maps are
explicit compatibility data. Exactness over Q_p is proved from
Mathlib localization flatness, not a new exactness hypothesis. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open scoped TensorProduct
noncomputable section
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 2048

section Rationalization
variable {K M : Type u} [Field K] [Field M] [Algebra K M]
  {B : AbelianVarietyData K} {L : IntermediateField K M}
  {p : ℕ} [Fact (Nat.Prime p)]

abbrev IntegralTorus (U : UniformizationPoints B L p) :=
  Module88.TateGroup (GeometricPoints (M := M) U.torus) p
abbrev IntegralAbelian (_U : UniformizationPoints B L p) :=
  Module88.TateGroup (GeometricPoints (M := M) B.G) p
abbrev IntegralPeriod (U : UniformizationPoints B L p) :=
  Module88.PeriodCompletion U.lattice p

variable (U : UniformizationPoints B L p)
variable [Module ℤ_[p] (IntegralTorus U)]
  [Module ℤ_[p] (IntegralAbelian U)] [Module ℤ_[p] (IntegralPeriod U)]

/-- The actual integral injection with its Z_p-linearity. -/
def integralToricLinear
    (hs : ∀ (a : ℤ_[p]) (x : IntegralTorus U),
      Module88.tateMap U.quotient p (a • x) = a • Module88.tateMap U.quotient p x) :
    IntegralTorus U →ₗ[ℤ_[p]] IntegralAbelian U where
  toFun := Module88.tateMap U.quotient p
  map_add' := map_add _
  map_smul' := hs

/-- The actual integral boundary with its Z_p-linearity. -/
def integralPeriodLinear
    (hs : ∀ (a : ℤ_[p]) (x : IntegralAbelian U),
      Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p (a • x) =
      a • Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p x) :
    IntegralAbelian U →ₗ[ℤ_[p]] IntegralPeriod U where
  toFun := Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p
  map_add' := map_add _
  map_smul' := hs

/-- Tensor the genuine integral maps, over the p-adic integers,
with the field of p-adic numbers. No rational exactness is assumed. -/
theorem rational_raynaud_exact
    (hi : ∀ (a : ℤ_[p]) (x : IntegralTorus U),
      Module88.tateMap U.quotient p (a • x) = a • Module88.tateMap U.quotient p x)
    (hq : ∀ (a : ℤ_[p]) (x : IntegralAbelian U),
      Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p (a • x) =
      a • Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p x) :
    Function.Injective ((integralToricLinear U hi).baseChange ℚ_[p]) ∧
      Function.Exact ((integralToricLinear U hi).baseChange ℚ_[p])
        ((integralPeriodLinear U hq).baseChange ℚ_[p]) ∧
      Function.Surjective ((integralPeriodLinear U hq).baseChange ℚ_[p]) := by
  obtain ⟨hinj,hex,hsurj⟩ := actual_integral_raynaud_exact U
  let i := integralToricLinear U hi
  let q := integralPeriodLinear U hq
  have hI : Function.Injective i := hinj
  have hE : Function.Exact i q := by
    intro y
    exact hex y
  have hQ : Function.Surjective q := hsurj
  letI : Module.Flat ℤ_[p] ℚ_[p] :=
    IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])
  have hIR : Function.Injective (i.lTensor ℚ_[p]) :=
    Module.Flat.lTensor_preserves_injective_linearMap i hI
  have hER : Function.Exact (i.lTensor ℚ_[p]) (q.lTensor ℚ_[p]) :=
    Module.Flat.lTensor_exact ℚ_[p] hE
  have hQR : Function.Surjective (q.baseChange ℚ_[p]) :=
    LinearMap.baseChange_surjective ℚ_[p] hQ
  exact ⟨hIR,hER,hQR⟩

/-- The manuscript period lattice is Y tensor Q_p, not an arbitrary
auxiliary vector space. This comparison records the standard
identification of the rationalized p-adic completion of a finite
free Z-lattice with its rational scalar extension. The comparison
is still a supplied input, to be constructed or justified separately.
The period map below is nevertheless the actual integral map
after tensoring, followed by this specified linear equivalence. -/
def rationalPeriodToLattice
    (hq : ∀ (a : ℤ_[p]) (x : IntegralAbelian U),
      Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p (a • x) =
      a • Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p x)
    (e : (ℚ_[p] ⊗[ℤ_[p]] IntegralPeriod U) ≃ₗ[ℚ_[p]]
      (ℚ_[p] ⊗[ℤ] U.lattice)) :
    (ℚ_[p] ⊗[ℤ_[p]] IntegralAbelian U) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ] U.lattice) :=
  e.toLinearMap.comp ((integralPeriodLinear U hq).baseChange ℚ_[p])

theorem rational_period_lattice_exact
    (hi : ∀ (a : ℤ_[p]) (x : IntegralTorus U),
      Module88.tateMap U.quotient p (a • x) = a • Module88.tateMap U.quotient p x)
    (hq : ∀ (a : ℤ_[p]) (x : IntegralAbelian U),
      Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p (a • x) =
      a • Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p x)
    (e : (ℚ_[p] ⊗[ℤ_[p]] IntegralPeriod U) ≃ₗ[ℚ_[p]]
      (ℚ_[p] ⊗[ℤ] U.lattice)) :
    Function.Injective ((integralToricLinear U hi).baseChange ℚ_[p]) ∧
      Function.Exact ((integralToricLinear U hi).baseChange ℚ_[p])
        (rationalPeriodToLattice U hq e) ∧
      Function.Surjective (rationalPeriodToLattice U hq e) := by
  obtain ⟨hI,hE,hQ⟩ := rational_raynaud_exact U hi hq
  refine ⟨hI,?_,e.surjective.comp hQ⟩
  intro y
  change e (((integralPeriodLinear U hq).baseChange ℚ_[p]) y) = 0 ↔ _
  have hzero : e (((integralPeriodLinear U hq).baseChange ℚ_[p]) y) = 0 ↔
      ((integralPeriodLinear U hq).baseChange ℚ_[p]) y = 0 := by
    constructor
    · intro h
      apply e.injective
      simpa only [map_zero] using h
    · intro h
      rw [h,map_zero]
  exact hzero.trans (hE y)

end Rationalization
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.integralToricLinear
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.integralPeriodLinear
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.rational_raynaud_exact
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.rational_period_lattice_exact


/-! Final bridge: the period comparison is constructed from the
rationalization of the integral geometric sequence. Only the standard
comparison of modules and restricted actions is supplied, not exactness
or the conclusion of manuscript lemma 36. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 2048

section Assembly
variable {K M V : Type} [Field K] [Field M] [Algebra K M]
  {p : ℕ} [Fact (Nat.Prime p)]
  [AddCommGroup V] [Module ℚ_[p] V]
  {B : AbelianVarietyData K} {L : IntermediateField K M}
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (chi : (M ≃ₐ[K] M) →* ℚ_[p])

/-- The standard geometric/rational comparison data on the specified
uniformization. The maps in the conditions are the actual rationalized
integral maps. The comparison of the torus with d copies of the Tate
twist is encoded by coordinates and its restricted scalar action.
The isomorphism of the ambient Tate module is common to the specified V.
No descended G_K-action or intrinsic kernel equality is assumed. -/
structure RationalUniformizationData where
  U : UniformizationPoints B L p
  [torusModule : Module ℤ_[p] (IntegralTorus U)]
  [abelianModule : Module ℤ_[p] (IntegralAbelian U)]
  [periodModule : Module ℤ_[p] (IntegralPeriod U)]
  hi : ∀ (a : ℤ_[p]) (x : IntegralTorus U),
    Module88.tateMap U.quotient p (a • x) = a • Module88.tateMap U.quotient p x
  hq : ∀ (a : ℤ_[p]) (x : IntegralAbelian U),
    Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p (a • x) =
      a • Module88.periodMap U.quotient U.lattice U.quotientKer U.quotientSurj p x
  latticeEquiv : (ℚ_[p] ⊗[ℤ_[p]] IntegralPeriod U) ≃ₗ[ℚ_[p]]
    (ℚ_[p] ⊗[ℤ] U.lattice)
  torusEquiv : (ℚ_[p] ⊗[ℤ_[p]] IntegralTorus U) ≃ₗ[ℚ_[p]] (Fin B.dim → ℚ_[p])
  ambientEquiv : (ℚ_[p] ⊗[ℤ_[p]] IntegralAbelian U) ≃ₗ[ℚ_[p]] V
  torusAction : ∀ h ∈ L.fixingSubgroup, ∀ x : ℚ_[p] ⊗[ℤ_[p]] IntegralTorus U,
    rho h (ambientEquiv (((integralToricLinear U hi).baseChange ℚ_[p]) x)) =
      chi h • ambientEquiv (((integralToricLinear U hi).baseChange ℚ_[p]) x)
  periodAction : ∀ h ∈ L.fixingSubgroup, ∀ v : V,
    rationalPeriodToLattice U hq latticeEquiv (ambientEquiv.symm (rho h v)) =
      rationalPeriodToLattice U hq latticeEquiv (ambientEquiv.symm v)

attribute [instance] RationalUniformizationData.torusModule
  RationalUniformizationData.abelianModule RationalUniformizationData.periodModule

/-- Transport the actual toric injection to the fixed rational Tate space. -/
def actualRationalInclusion (D : RationalUniformizationData (B := B) (L := L) rho chi) :
    (ℚ_[p] ⊗[ℤ_[p]] IntegralTorus D.U) →ₗ[ℚ_[p]] V :=
  D.ambientEquiv.toLinearMap.comp ((integralToricLinear D.U D.hi).baseChange ℚ_[p])

/-- Transport the actual period map to the fixed rational Tate space. -/
def actualRationalPeriod (D : RationalUniformizationData (B := B) (L := L) rho chi) :
    V →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ] D.U.lattice) :=
  (rationalPeriodToLattice D.U D.hq D.latticeEquiv).comp D.ambientEquiv.symm.toLinearMap

theorem transported_raynaud_exact
    (D : RationalUniformizationData (B := B) (L := L) rho chi) :
    Function.Injective (actualRationalInclusion rho chi D) ∧
      Function.Exact (actualRationalInclusion rho chi D) (actualRationalPeriod rho chi D) ∧
      Function.Surjective (actualRationalPeriod rho chi D) := by
  obtain ⟨hi,he,hq⟩ := rational_period_lattice_exact D.U D.hi D.hq D.latticeEquiv
  refine ⟨D.ambientEquiv.injective.comp hi,?_,hq.comp D.ambientEquiv.symm.surjective⟩
  intro v
  change rationalPeriodToLattice D.U D.hq D.latticeEquiv (D.ambientEquiv.symm v) = 0 ↔
    ∃ x, D.ambientEquiv (((integralToricLinear D.U D.hi).baseChange ℚ_[p]) x) = v
  constructor
  · intro hv
    obtain ⟨x,hx⟩ := (he (D.ambientEquiv.symm v)).mp hv
    refine ⟨x,?_⟩
    rw [hx,D.ambientEquiv.apply_symm_apply]
  · rintro ⟨x,hx⟩
    apply (he (D.ambientEquiv.symm v)).mpr
    refine ⟨x,?_⟩
    rw [← hx,D.ambientEquiv.symm_apply_apply]

/-- The intrinsic toric rank and kernel action now follow from the
rational exact sequence and the supplied split-torus comparison. -/
def comparisonFromActualRational
    (D : RationalUniformizationData (B := B) (L := L) rho chi) :
    SplitPeriodComparison rho chi L B.dim := by
  let i := actualRationalInclusion rho chi D
  let q := actualRationalPeriod rho chi D
  have hi : Function.Injective i := (transported_raynaud_exact rho chi D).1
  have he : Function.Exact i q := (transported_raynaud_exact rho chi D).2.1
  have hq : Function.Surjective q := (transported_raynaud_exact rho chi D).2.2
  have heq : q.ker = i.range := by
    ext v
    exact he v
  have hr : Module.finrank ℚ_[p] q.ker = B.dim := by
    rw [heq]
    have h1 := (LinearEquiv.ofInjective i hi).finrank_eq
    have h2 := D.torusEquiv.finrank_eq
    have h3 : Module.finrank ℚ_[p] (Fin B.dim → ℚ_[p]) = B.dim := by simp
    exact h1.symm.trans (h2.trans h3)
  refine {
    W := ℚ_[p] ⊗[ℤ] D.U.lattice
    q := q
    surj := hq
    kernelChar := ?_
    quotientTrivial := D.periodAction
    kernelRank := hr }
  intro v hv h hh
  obtain ⟨x,hx⟩ := (he v).mp hv
  rw [← hx]
  exact D.torusAction h hh x

/-- Ensure the computational fields of the comparison reduce to
the actual lattice and period map without elimination of a proof
of exactness into the data structure. -/
theorem comparisonFromActualRational_target
    (D : RationalUniformizationData (B := B) (L := L) rho chi) :
    (comparisonFromActualRational rho chi D).W = (ℚ_[p] ⊗[ℤ] D.U.lattice) := rfl

theorem comparisonFromActualRational_kernel
    (D : RationalUniformizationData (B := B) (L := L) rho chi) :
    (comparisonFromActualRational rho chi D).q.ker =
      (actualRationalPeriod rho chi D).ker := rfl

end Assembly

section Certificate
variable {K M V E : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
  {p : ℕ} [Fact (Nat.Prime p)]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] M] [IsScalarTower ℚ_[p] K M]
  [Field E] [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {B : AbelianVarietyData K}
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (chi : (M ≃ₐ[K] M) →* ℚ_[p])

/-- Normality from the genuine finite Galois restriction map. -/
theorem fixingSubgroup_conjugation (L : IntermediateField K M) [IsGalois K L]
    (g h : M ≃ₐ[K] M) (hh : h ∈ L.fixingSubgroup) :
    g⁻¹*h*g ∈ L.fixingSubgroup := by
  have hk := L.restrictNormalHom_ker
  rw [← hk] at hh ⊢
  have ht : AlgEquiv.restrictNormalHom L h = 1 := hh
  change AlgEquiv.restrictNormalHom L (g⁻¹*h*g) = 1
  rw [map_mul, map_mul, map_inv, ht]
  calc
    (AlgEquiv.restrictNormalHom L g)⁻¹ * 1 * AlgEquiv.restrictNormalHom L g =
        (AlgEquiv.restrictNormalHom L g)⁻¹ * AlgEquiv.restrictNormalHom L g := by
          rw [_root_.mul_one]
    _ = 1 := _root_.inv_mul_cancel _

/-- All the descent deductions for one specified split extension of
the actual abelian variety, relative to the explicit geometric
comparison, cyclotomic tower and commuting RM action on V.
The period map is obtained from integral uniformization, not assumed.
The global geometric identification of rho and rm must be reviewed
before awarding a manuscript certificate. -/
theorem lemma36_rational_descent_candidate
    (L : IntermediateField K M) [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional ℚ_[p] L]
    (D : RationalUniformizationData (B := B) (L := L) rho chi)
    (C : CyclotomicTower p chi)
    (rm : E →+* Module.End ℚ_[p] V)
    (hc : ∀ a g v, rho g (rm a v) = rm a (rho g v)) :
    let S := Module13.characterSubspace (fun g => rho g) (L.fixingSubgroup : Set _) chi
    let hn := fixingSubgroup_conjugation L
    (actualRationalPeriod rho chi D).ker = S ∧
    Function.Exact (actualRationalInclusion rho chi D) (actualRationalPeriod rho chi D) ∧
    (∀ g v, v ∈ S → rho g v ∈ S) ∧
    (∀ a v, v ∈ S → rm a v ∈ S) ∧
    Nonempty ((V ⧸ S) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ] D.U.lattice)) ∧
    (∀ h ∈ L.fixingSubgroup, descendedPeriodRepresentation rho L.fixingSubgroup chi hn h = 1) ∧
    (Set.range (descendedPeriodRepresentation rho L.fixingSubgroup chi hn)).Finite ∧
    (∀ a g x, descendedPeriodRepresentation rho L.fixingSubgroup chi hn g
      (descendedRM rho L.fixingSubgroup chi rm hc a x) =
      descendedRM rho L.fixingSubgroup chi rm hc a
        (descendedPeriodRepresentation rho L.fixingSubgroup chi hn g x)) := by
  dsimp only
  let A := comparisonFromActualRational rho chi D
  have hnt := cyclotomic_nontrivial_on_fixingSubgroup
    (Fact.out : Nat.Prime p).two_le C L
  obtain ⟨he,hg,hr,hw,ht,hfin⟩ :=
    actual_galois_period_descent rho chi L B.dim A hnt (fixingSubgroup_conjugation L)
  have he' : (actualRationalPeriod rho chi D).ker =
      Module13.characterSubspace (fun g => rho g) (L.fixingSubgroup : Set _) chi := he
  refine ⟨he',(transported_raynaud_exact rho chi D).2.1,?_,?_,hw,ht,hfin,?_⟩
  · intro g v hv
    rw [← he'] at hv ⊢
    exact hg g v hv
  · intro a v hv
    rw [← he'] at hv ⊢
    exact hr (rm a) (hc a) v hv
  · intro a g x
    exact descendedRM_equivariant rho L.fixingSubgroup chi
      (fixingSubgroup_conjugation L) rm hc a g x

/-- Independence for the actual rational period maps over two
splitting fields and their actual compositum. Nontriviality on
all three subgroups is proved from the same cyclotomic tower. -/
theorem lemma36_actual_field_independence
    (L J : IntermediateField K M)
    [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] J]
    [FiniteDimensional ℚ_[p] (L ⊔ J : IntermediateField K M)]
    (D : RationalUniformizationData (B := B) (L := L) rho chi)
    (D' : RationalUniformizationData (B := B) (L := J) rho chi)
    (D'' : RationalUniformizationData (B := B) (L := L ⊔ J) rho chi)
    (C : CyclotomicTower p chi) :
    (actualRationalPeriod rho chi D).ker = (actualRationalPeriod rho chi D').ker := by
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  exact independent_actual_compositum rho chi L J B.dim
    (comparisonFromActualRational rho chi D)
    (comparisonFromActualRational rho chi D')
    (comparisonFromActualRational rho chi D'')
    (cyclotomic_nontrivial_on_fixingSubgroup hp C L)
    (cyclotomic_nontrivial_on_fixingSubgroup hp C J)
    (cyclotomic_nontrivial_on_fixingSubgroup hp C (L ⊔ J))

end Certificate
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.transported_raynaud_exact
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.comparisonFromActualRational
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.fixingSubgroup_conjugation
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.lemma36_rational_descent_candidate
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.lemma36_actual_field_independence


/-! Functoriality of the actual geometric point and Tate actions.
A rational real-multiplication element is a rational quasi-endomorphism
by manuscript prop:RM-algebraic, not necessarily an integral morphism.
We derive commutation from composition, then pass to scalar multiples
on the rational Tate module. No commuting RM hypothesis is needed
once these geometric comparisons are supplied. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.RaynaudNaturality
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 2048

section Geometric
variable {K M : Type} [Field K] [Field M] [Algebra K M]
  (B : AbelianVarietyData K)

abbrev PointSource : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M)))

/-- The morphism of the geometric point source given by an actual
K-automorphism of the common algebraic closure. -/
def galoisPointSource (g : M ≃ₐ[K] M) :
    PointSource (K := K) (M := M) ⟶ PointSource (K := K) (M := M) :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K M)) =
        Spec.map (CommRingCat.ofHom (algebraMap K M))
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact g.commutes x)

/-- The geometric Galois action on points is precomposition. -/
def galoisPoints (g : M ≃ₐ[K] M) :
    GeometricPoints (M := M) B.G →+ GeometricPoints (M := M) B.G where
  toFun x := Additive.ofMul (galoisPointSource g ≫ x.toMul)
  map_zero' := by
    change galoisPointSource g ≫ (1 : PointSource (K := K) (M := M) ⟶ B.G.X) = 1
    exact MonObj.comp_one _
  map_add' x y := by
    change galoisPointSource g ≫ (x.toMul * y.toMul) =
      (galoisPointSource g ≫ x.toMul) * (galoisPointSource g ≫ y.toMul)
    exact MonObj.comp_mul _ _ _

/-- An actual K-defined algebraic group endomorphism acts by
postcomposition. -/
def algebraicPoints (f : B.G ⟶ B.G) :
    GeometricPoints (M := M) B.G →+ GeometricPoints (M := M) B.G where
  toFun x := Additive.ofMul (x.toMul ≫ f.hom.hom.hom)
  map_zero' := by
    change (1 : PointSource (K := K) (M := M) ⟶ B.G.X) ≫
      f.hom.hom.hom = (1 : PointSource (K := K) (M := M) ⟶ B.G.X)
    exact MonObj.one_comp _
  map_add' x y := by
    change (x.toMul * y.toMul) ≫ f.hom.hom.hom =
      (x.toMul ≫ f.hom.hom.hom) * (y.toMul ≫ f.hom.hom.hom)
    exact MonObj.mul_comp _ _ _

theorem geometric_points_commute (g : M ≃ₐ[K] M) (f : B.G ⟶ B.G)
    (x : GeometricPoints (M := M) B.G) :
    galoisPoints B g (algebraicPoints B f x) =
      algebraicPoints B f (galoisPoints B g x) := by
  change galoisPointSource g ≫ (x.toMul ≫ f.hom.hom.hom) =
    (galoisPointSource g ≫ x.toMul) ≫ f.hom.hom.hom
  exact (Category.assoc _ _ _).symm

end Geometric

section TateNaturality
variable {A : Type*} [AddCommGroup A]

theorem tate_actions_commute (p : ℕ) (f g : A →+ A)
    (hc : ∀ x, f (g x) = g (f x)) (x : Module88.TateGroup A p) :
    tateAction f p (tateAction g p x) = tateAction g p (tateAction f p x) := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  exact hc (x.val n : A)

variable {p : ℕ} [Fact (Nat.Prime p)] [Module ℤ_[p] (Module88.TateGroup A p)]

def linearTateAction (f : A →+ A)
    (hf : ∀ (a : ℤ_[p]) (x : Module88.TateGroup A p),
      tateAction f p (a • x) = a • tateAction f p x) :
    Module.End ℤ_[p] (Module88.TateGroup A p) where
  toFun := tateAction f p
  map_add' := map_add _
  map_smul' := hf

theorem rational_tate_actions_commute (f g : A →+ A)
    (hf : ∀ (a : ℤ_[p]) (x : Module88.TateGroup A p),
      tateAction f p (a • x) = a • tateAction f p x)
    (hg : ∀ (a : ℤ_[p]) (x : Module88.TateGroup A p),
      tateAction g p (a • x) = a • tateAction g p x)
    (hc : ∀ x, f (g x) = g (f x))
    (x : ℚ_[p] ⊗[ℤ_[p]] Module88.TateGroup A p) :
    ((linearTateAction f hf).baseChange ℚ_[p])
      (((linearTateAction g hg).baseChange ℚ_[p]) x) =
    ((linearTateAction g hg).baseChange ℚ_[p])
      (((linearTateAction f hf).baseChange ℚ_[p]) x) := by
  have h : (linearTateAction f hf).comp (linearTateAction g hg) =
      (linearTateAction g hg).comp (linearTateAction f hf) := by
    apply LinearMap.ext
    intro y
    exact tate_actions_commute p f g hc y
  have h' := congrArg (fun u : Module.End ℤ_[p] (Module88.TateGroup A p) =>
    u.baseChange ℚ_[p]) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h'
  exact LinearMap.congr_fun h' x

end TateNaturality

section ActualRM
variable {K M V E : Type} [Field K] [Field M] [Algebra K M]
  {p : ℕ} [Fact (Nat.Prime p)] [Field E]
  [AddCommGroup V] [Module ℚ_[p] V]
  (B : AbelianVarietyData K)
  [Module ℤ_[p] (Module88.TateGroup (GeometricPoints (M := M) B.G) p)]
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (rm : E →+* Module.End ℚ_[p] V)

/-- The comparison is with the actual geometric Galois action and
K-defined quasi-endomorphisms. The denominator can be absorbed in
a Q_p scalar, as appropriate on the rational Tate space. The
commutation conclusion is deliberately not a field of this data. -/
structure GeometricActionComparison where
  ambient : (ℚ_[p] ⊗[ℤ_[p]] Module88.TateGroup
      (GeometricPoints (M := M) B.G) p) ≃ₗ[ℚ_[p]] V
  galoisLinear : ∀ (g : M ≃ₐ[K] M) (a : ℤ_[p])
      (x : Module88.TateGroup (GeometricPoints (M := M) B.G) p),
    tateAction (galoisPoints B g) p (a • x) =
      a • tateAction (galoisPoints B g) p x
  endLinear : ∀ (f : B.G ⟶ B.G) (a : ℤ_[p])
      (x : Module88.TateGroup (GeometricPoints (M := M) B.G) p),
    tateAction (algebraicPoints (M := M) B f) p (a • x) =
      a • tateAction (algebraicPoints (M := M) B f) p x
  galoisAgrees : ∀ g x, rho g (ambient x) =
    ambient (((linearTateAction (galoisPoints B g) (galoisLinear g)).baseChange ℚ_[p]) x)
  rmAgrees : ∀ a : E, ∃ (c : ℚ_[p]) (f : B.G ⟶ B.G),
    ∀ x, rm a (ambient x) =
      c • ambient (((linearTateAction (algebraicPoints (M := M) B f)
        (endLinear f)).baseChange ℚ_[p]) x)

theorem geometric_rm_commutes (D : GeometricActionComparison B rho rm) :
    ∀ a g v, rho g (rm a v) = rm a (rho g v) := by
  intro a g v
  obtain ⟨x,rfl⟩ := D.ambient.surjective v
  obtain ⟨c,f,hf⟩ := D.rmAgrees a
  rw [hf, map_smul, D.galoisAgrees, D.galoisAgrees, hf]
  congr 2
  exact rational_tate_actions_commute (galoisPoints B g)
    (algebraicPoints (M := M) B f) (D.galoisLinear g) (D.endLinear f)
    (geometric_points_commute B g f) x

end ActualRM
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.geometric_points_commute
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.tate_actions_commute
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.rational_tate_actions_commute
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.geometric_rm_commutes


/-! Unified geometric descent. The comparison for the geometric actions
uses exactly the Z_p-module and the ambient rational Tate equivalence
from the Raynaud uniformization; a second independent comparison is
not introduced. The separate commuting-endomorphism hypothesis is
replaced by the verified geometric functoriality theorem. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.RaynaudNaturality
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 2048

section Unified
variable {K M V E : Type} [Field K] [Field M] [Algebra K M]
  {p : ℕ} [Fact (Nat.Prime p)] [Field E]
  [AddCommGroup V] [Module ℚ_[p] V]
  {B : AbelianVarietyData K} {L : IntermediateField K M}
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (chi : (M ≃ₐ[K] M) →* ℚ_[p])
  (rm : E →+* Module.End ℚ_[p] V)

/-- Geometric action comparison on the *same* integral abelian Tate
module as the Raynaud sequence, with equality of ambient maps. This
packages comparison data only, not Galois commutation or descent. -/
structure SameUniformizationActions
    (D : RationalUniformizationData (B := B) (L := L) rho chi) where
  comparison : letI : Module ℤ_[p] (IntegralAbelian D.U) := D.abelianModule
               GeometricActionComparison B rho rm
  sameAmbient : letI : Module ℤ_[p] (IntegralAbelian D.U) := D.abelianModule
                comparison.ambient = D.ambientEquiv

theorem same_uniformization_rm_commutes
    (D : RationalUniformizationData (B := B) (L := L) rho chi)
    (A : SameUniformizationActions rho chi rm D) :
    ∀ a g v, rho g (rm a v) = rm a (rho g v) := by
  letI : Module ℤ_[p] (IntegralAbelian D.U) := D.abelianModule
  exact geometric_rm_commutes B rho rm A.comparison

end Unified

section UnifiedCertificate
variable {K M V E : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
  {p : ℕ} [Fact (Nat.Prime p)]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] M] [IsScalarTower ℚ_[p] K M]
  [Field E] [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {B : AbelianVarietyData K}
  (rho : Representation ℚ_[p] (M ≃ₐ[K] M) V)
  (chi : (M ≃ₐ[K] M) →* ℚ_[p])
  (rm : E →+* Module.End ℚ_[p] V)

/-- Manuscript lemma 36, with the geometric RM comparison on the same
rational uniformization. The commuting action is a theorem, not an
independent premise. The remaining external inputs and prior
manuscript dependencies are listed in FOCUS_LEMMA_36.md. -/
theorem lemma36_unified_geometric_descent
    (L : IntermediateField K M) [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional ℚ_[p] L]
    (D : RationalUniformizationData (B := B) (L := L) rho chi)
    (C : CyclotomicTower p chi)
    (A : SameUniformizationActions rho chi rm D) :
    let S := Module13.characterSubspace (fun g => rho g) (L.fixingSubgroup : Set _) chi
    let hn := fixingSubgroup_conjugation L
    let hc := same_uniformization_rm_commutes rho chi rm D A
    Function.Injective (actualRationalInclusion rho chi D) ∧
    (actualRationalPeriod rho chi D).ker = S ∧
    Function.Exact (actualRationalInclusion rho chi D) (actualRationalPeriod rho chi D) ∧
    Function.Surjective (actualRationalPeriod rho chi D) ∧
    (∀ g v, v ∈ S → rho g v ∈ S) ∧
    (∀ a v, v ∈ S → rm a v ∈ S) ∧
    Nonempty ((V ⧸ S) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ] D.U.lattice)) ∧
    (∀ h ∈ L.fixingSubgroup, descendedPeriodRepresentation rho L.fixingSubgroup chi hn h = 1) ∧
    (Set.range (descendedPeriodRepresentation rho L.fixingSubgroup chi hn)).Finite ∧
    (∀ a g x, descendedPeriodRepresentation rho L.fixingSubgroup chi hn g
      (descendedRM rho L.fixingSubgroup chi rm hc a x) =
      descendedRM rho L.fixingSubgroup chi rm hc a
        (descendedPeriodRepresentation rho L.fixingSubgroup chi hn g x)) := by
  dsimp only
  obtain ⟨hi,_,hq⟩ := transported_raynaud_exact rho chi D
  obtain ⟨hk,he,hg,hr,hw,ht,hfin,hcomm⟩ :=
    lemma36_rational_descent_candidate rho chi L D C rm
      (same_uniformization_rm_commutes rho chi rm D A)
  exact ⟨hi,hk,he,hq,hg,hr,hw,ht,hfin,hcomm⟩

end UnifiedCertificate
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.same_uniformization_rm_commutes
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.lemma36_unified_geometric_descent


/-! Finite-free lattice coordinates, actual cyclotomic character, and
the algebraic generator of the primitive real multiplication.
These are further correspondence proofs, not a manuscript certificate. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.RaynaudNaturality
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2048

section Lattice
variable {T : Type*} [AddCommGroup T] (Y : AddSubgroup T)
  {d : ℕ} (b : Module.Basis (Fin d) ℤ Y)

/-- Reduction in the coordinates of the actual integral lattice. -/
def latticeResidue (m : ℕ) : Y →+ (Fin d → ZMod m) where
  toFun y i := (b.equivFun y i : ZMod m)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [map_add]

theorem latticeResidue_surjective (m : ℕ) :
    Function.Surjective (latticeResidue Y b m) := by
  intro x
  choose z hz using fun i => ZMod.intCast_surjective (x i)
  refine ⟨b.equivFun.symm z, ?_⟩
  funext i
  change (b.equivFun (b.equivFun.symm z) i : ZMod m) = x i
  rw [LinearEquiv.apply_symm_apply]
  exact hz i

theorem latticeResidue_kernel (m : ℕ) :
    (latticeResidue Y b m).ker = Module56.multiples Y m := by
  classical
  ext y
  change latticeResidue Y b m y = 0 ↔ ∃ z : Y, m • z = y
  constructor
  · intro h
    have hd : ∀ i, (m : ℤ) ∣ b.equivFun y i := by
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      exact congrFun h i
    choose z hz using hd
    refine ⟨b.equivFun.symm z, ?_⟩
    apply b.equivFun.injective
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    funext i
    change m • z i = b.equivFun y i
    simpa only [nsmul_eq_mul] using (hz i).symm
  · rintro ⟨z,rfl⟩
    rw [map_nsmul]
    funext i
    change m • (b.equivFun z i : ZMod m) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The actual quotient Y/mY, rather than an abstract vector space. -/
def latticeQuotientCoordinates (m : ℕ) :
    (Y ⧸ Module56.multiples Y m) ≃+ (Fin d → ZMod m) :=
  (QuotientAddGroup.quotientAddEquivOfEq (latticeResidue_kernel Y b m).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (latticeResidue Y b m)
      (latticeResidue_surjective Y b m))

theorem latticeQuotientCoordinates_mk (m : ℕ) (y : Y) :
    latticeQuotientCoordinates Y b m (y : Y ⧸ Module56.multiples Y m) =
      latticeResidue Y b m y := rfl

theorem latticeQuotientCoordinates_transition (p n : ℕ)
    (x : Y ⧸ Module56.multiples Y (p^(n+1))) (i : Fin d) :
    latticeQuotientCoordinates Y b (p^n) (Module88.periodTransition Y p n x) i =
      ZMod.cast (latticeQuotientCoordinates Y b (p^(n+1)) x i) := by
  refine Quotient.inductionOn' x ?_
  intro y
  rw [Module88.periodTransition_mk, latticeQuotientCoordinates_mk,
    latticeQuotientCoordinates_mk]
  change (b.equivFun y i : ZMod (p^n)) =
    ZMod.cast (b.equivFun y i : ZMod (p^(n+1)))
  exact (ZMod.cast_intCast (pow_dvd_pow p (Nat.le_succ n)) _).symm

/-- Once the compatible residue coordinates have been assembled into
the p-adic basis comparison, rationalization is the standard
cancellation of consecutive base changes, not a dimension argument. -/
def rationalizeCompletedLattice {p : ℕ} [Fact (Nat.Prime p)]
    [Module ℤ_[p] (Module88.PeriodCompletion Y p)]
    (e : Module88.PeriodCompletion Y p ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] Y)) :
    (ℚ_[p] ⊗[ℤ_[p]] Module88.PeriodCompletion Y p) ≃ₗ[ℚ_[p]]
      (ℚ_[p] ⊗[ℤ] Y) :=
  (TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl ℚ_[p] ℚ_[p]) e).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[p] ℚ_[p] ℚ_[p] Y)

end Lattice

section PadicLimit
variable (p : ℕ) [Fact (Nat.Prime p)]

/-- All compatible coefficient residues, with the actual ring
structure inherited from the product of the finite residue rings. -/
def padicResidueLimit : Subring (∀ n : ℕ, ZMod (p^n)) where
  carrier := {x | ∀ m n (h : m ≤ n),
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m)) (x n) = x m}
  zero_mem' := by intro m n h; exact map_zero _
  one_mem' := by intro m n h; exact map_one _
  add_mem' := by
    intro x y hx hy m n h
    change ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m)) (x n + y n) = x m + y m
    rw [map_add,hx m n h,hy m n h]
  mul_mem' := by
    intro x y hx hy m n h
    change ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m)) (x n * y n) = x m * y m
    rw [map_mul,hx m n h,hy m n h]
  neg_mem' := by
    intro x hx m n h
    change ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m)) (-x n) = -x m
    rw [map_neg,hx m n h]

def padicLimitEval (n : ℕ) : padicResidueLimit p →+* ZMod (p^n) where
  toFun x := x.val n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem padicLimitEval_compatible (m n : ℕ) (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p h) _).comp (padicLimitEval p n) =
      padicLimitEval p m := by
  ext x
  exact x.property m n h

def padicLimitReduce : ℤ_[p] →+* padicResidueLimit p where
  toFun x := ⟨fun n => PadicInt.toZModPow n x, by
    intro m n h
    exact PadicInt.cast_toZModPow m n h x⟩
  map_zero' := by apply Subtype.ext; funext n; exact map_zero _
  map_one' := by apply Subtype.ext; funext n; exact map_one _
  map_add' x y := by apply Subtype.ext; funext n; exact map_add _ x y
  map_mul' x y := by apply Subtype.ext; funext n; exact map_mul _ x y

def padicLimitLift : padicResidueLimit p →+* ℤ_[p] :=
  PadicInt.lift (padicLimitEval_compatible p)

theorem padicLimitLift_eval (x : padicResidueLimit p) (n : ℕ) :
    PadicInt.toZModPow n (padicLimitLift p x) = x.val n :=
  DFunLike.congr_fun (PadicInt.lift_spec (padicLimitEval_compatible p) n) x

/-- The actual inverse limit of Z/p^n, proved by Mathlib's universal
property of the p-adic integers. -/
def padicResidueLimitEquiv : padicResidueLimit p ≃+* ℤ_[p] :=
  RingEquiv.ofRingHom (padicLimitLift p) (padicLimitReduce p)
    (by
      apply RingHom.ext
      intro x
      change padicLimitLift p (padicLimitReduce p x) = x
      apply PadicInt.ext_of_toZModPow.mp
      intro n
      exact padicLimitLift_eval p (padicLimitReduce p x) n)
    (by
      apply RingHom.ext
      intro x
      apply Subtype.ext
      funext n
      change PadicInt.toZModPow n (padicLimitLift p x) = x.val n
      exact padicLimitLift_eval p x n)

/-- Adjacent compatibility implies compatibility at every pair of levels. -/
theorem padicResidues_compatible_of_succ
    (x : ∀ n : ℕ, ZMod (p^n))
    (h : ∀ n, ZMod.cast (x (n+1)) = x n) :
    ∀ m n (hm : m ≤ n),
      ZMod.castHom (pow_dvd_pow p hm) (ZMod (p^m)) (x n) = x m := by
  intro m n
  induction n generalizing m with
  | zero =>
    intro hm
    have he : m = 0 := by omega
    subst m
    rw [ZMod.castHom_self]
    rfl
  | succ n ih =>
    intro hm
    by_cases he : m = n+1
    · subst m
      rw [ZMod.castHom_self]
      rfl
    · have hm' : m ≤ n := by omega
      have hs : ZMod.castHom (pow_dvd_pow p (Nat.le_succ n))
          (ZMod (p^n)) (x (n+1)) = x n := h n
      calc
        ZMod.castHom (pow_dvd_pow p hm) (ZMod (p^m)) (x (n+1)) =
            ZMod.castHom (pow_dvd_pow p hm') (ZMod (p^m))
              (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n))
                (ZMod (p^n)) (x (n+1))) := by
                  rw [← RingHom.comp_apply, ZMod.castHom_comp]
        _ = x m := by rw [hs]; exact ih m hm'

end PadicLimit

section CompletedLattice
variable {T : Type*} [AddCommGroup T] (Y : AddSubgroup T)
  {d : ℕ} (b : Module.Basis (Fin d) ℤ Y)
  (p : ℕ) [Fact (Nat.Prime p)]

/-- The residue system of the ith coordinate of the actual period
completion. Compatibility follows from the actual quotient transitions. -/
def latticeCoordinateResidues (x : Module88.PeriodCompletion Y p) (i : Fin d) :
    padicResidueLimit p :=
  ⟨fun n => latticeQuotientCoordinates Y b (p^n) (x.val n) i,
    padicResidues_compatible_of_succ p _ (by
      intro n
      have h := latticeQuotientCoordinates_transition Y b p n (x.val (n+1)) i
      rw [x.property n] at h
      exact h.symm)⟩

/-- Recover an actual compatible system of period quotient classes
from p-adic coordinates, using the inverse finite quotient maps. -/
def periodCompletionOfCoordinates (z : Fin d → ℤ_[p]) :
    Module88.PeriodCompletion Y p :=
  ⟨fun n => (latticeQuotientCoordinates Y b (p^n)).symm
      (fun i => PadicInt.toZModPow n (z i)), by
    intro n
    apply (latticeQuotientCoordinates Y b (p^n)).injective
    funext i
    rw [latticeQuotientCoordinates_transition,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n) (z i)⟩

/-- An additive equivalence for the inverse limit of the actual
finite-level period quotients, not a dimension-only comparison. -/
def periodCompletionCoordinates :
    Module88.PeriodCompletion Y p ≃+ (Fin d → ℤ_[p]) where
  toFun x i := padicLimitLift p (latticeCoordinateResidues Y b p x i)
  invFun := periodCompletionOfCoordinates Y b p
  left_inv x := by
    apply Subtype.ext
    funext n
    apply (latticeQuotientCoordinates Y b (p^n)).injective
    change latticeQuotientCoordinates Y b (p^n)
      ((latticeQuotientCoordinates Y b (p^n)).symm
        (fun i => PadicInt.toZModPow n
          (padicLimitLift p (latticeCoordinateResidues Y b p x i)))) =
      latticeQuotientCoordinates Y b (p^n) (x.val n)
    rw [AddEquiv.apply_symm_apply]
    funext i
    exact padicLimitLift_eval p (latticeCoordinateResidues Y b p x i) n
  right_inv z := by
    funext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change PadicInt.toZModPow n
      (padicLimitLift p
        (latticeCoordinateResidues Y b p (periodCompletionOfCoordinates Y b p z) i)) =
      PadicInt.toZModPow n (z i)
    rw [padicLimitLift_eval]
    change latticeQuotientCoordinates Y b (p^n)
      ((latticeQuotientCoordinates Y b (p^n)).symm
        (fun j => PadicInt.toZModPow n (z j))) i = _
    rw [AddEquiv.apply_symm_apply]
  map_add' x y := by
    funext i
    change padicLimitLift p (latticeCoordinateResidues Y b p (x+y) i) =
      padicLimitLift p (latticeCoordinateResidues Y b p x i) +
      padicLimitLift p (latticeCoordinateResidues Y b p y i)
    rw [← map_add]
    apply congrArg (padicLimitLift p)
    apply Subtype.ext
    funext n
    exact congrFun (map_add (latticeQuotientCoordinates Y b (p^n))
      (x.val n) (y.val n)) i

theorem periodCompletionCoordinates_reduce
    (x : Module88.PeriodCompletion Y p) (n : ℕ) (i : Fin d) :
    PadicInt.toZModPow n (periodCompletionCoordinates Y b p x i) =
      latticeQuotientCoordinates Y b (p^n) (x.val n) i :=
  padicLimitLift_eval p (latticeCoordinateResidues Y b p x i) n

/-- The Z_p module obtained from the actual residue coordinates.
Its scalar action is checked at every finite quotient below. -/
def periodCompletionModule : Module ℤ_[p] (Module88.PeriodCompletion Y p) :=
  (periodCompletionCoordinates Y b p).module ℤ_[p]

theorem periodCompletion_smul_reduce (a : ℤ_[p])
    (x : Module88.PeriodCompletion Y p) (n : ℕ) (i : Fin d) :
    letI := periodCompletionModule Y b p
    latticeQuotientCoordinates Y b (p^n) ((a • x).val n) i =
      PadicInt.toZModPow n a * latticeQuotientCoordinates Y b (p^n) (x.val n) i := by
  letI := periodCompletionModule Y b p
  rw [← periodCompletionCoordinates_reduce Y b p (a • x) n i,
    ← periodCompletionCoordinates_reduce Y b p x n i]
  change PadicInt.toZModPow n
    (((periodCompletionCoordinates Y b p).linearEquiv ℤ_[p]) (a • x) i) = _
  rw [map_smul]
  change PadicInt.toZModPow n (a * periodCompletionCoordinates Y b p x i) = _
  exact map_mul _ _ _

/-- Compare the actual completed lattice to the tensor extension of
the integral lattice by using the same integral basis on both sides. -/
def completedLatticeTensorEquiv :
    letI := periodCompletionModule Y b p
    Module88.PeriodCompletion Y p ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] Y) :=
  letI := periodCompletionModule Y b p
  ((periodCompletionCoordinates Y b p).linearEquiv ℤ_[p]).trans
    (b.baseChange ℤ_[p]).equivFun.symm

/-- The rational period comparison for the constructed completion. -/
def completedLatticeRationalEquiv :
    letI := periodCompletionModule Y b p
    (ℚ_[p] ⊗[ℤ_[p]] Module88.PeriodCompletion Y p) ≃ₗ[ℚ_[p]]
      (ℚ_[p] ⊗[ℤ] Y) :=
  letI := periodCompletionModule Y b p
  rationalizeCompletedLattice Y (completedLatticeTensorEquiv Y b p)

end CompletedLattice

section ActualCyclotomic
variable {K M : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
  (p : ℕ) [Fact (Nat.Prime p)] [Algebra ℚ_[p] K] [Algebra ℚ_[p] M]
  [IsScalarTower ℚ_[p] K M]

/-- The actual Mathlib p-adic cyclotomic character, restricted to
Gal(M/K) and embedded in Q_p. -/
def actualLocalCyclotomicCharacter : (M ≃ₐ[K] M) →* ℚ_[p] where
  toFun g := ((cyclotomicCharacter M p g.toRingEquiv).val : ℚ_[p])
  map_one' := by
    change ((cyclotomicCharacter M p (1 : M ≃+* M)).val : ℚ_[p]) = 1
    simp
  map_mul' g h := by
    change ((cyclotomicCharacter M p (g.toRingEquiv * h.toRingEquiv)).val : ℚ_[p]) =
      ((cyclotomicCharacter M p g.toRingEquiv).val : ℚ_[p]) *
      ((cyclotomicCharacter M p h.toRingEquiv).val : ℚ_[p])
    simp

theorem actual_character_one_fixes_primitive
    [∀ n, HasEnoughRootsOfUnity M (p^n)]
    (g : M ≃ₐ[K] M) (hg : actualLocalCyclotomicCharacter p g = 1)
    (n : ℕ) (z : M) (hz : IsPrimitiveRoot z (p^(n+1))) :
    g z = z := by
  have h1 : (cyclotomicCharacter M p g.toRingEquiv).val = (1 : ℤ_[p]) := by
    apply PadicInt.ext
    exact hg
  have hp : 1 < p^(n+1) :=
    one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt (Nat.succ_ne_zero n)
  change g.toRingEquiv z = z
  rw [cyclotomicCharacter.spec p g.toRingEquiv z hz.pow_eq_one, h1, map_one,
    ZMod.val_one'' hp.ne', pow_one]

/-- No independent character-fixing condition: derive it from the
actual character. The exact degree of the adjoined local root is
still an explicit prior-manuscript dependency. -/
def actualTowerOfRootDegrees
    [∀ n, HasEnoughRootsOfUnity M (p^n)]
    (z : ℕ → M)
    (hz : ∀ n, IsPrimitiveRoot (z n) (p^(n+1)))
    (hd : ∀ n, Module.finrank ℚ_[p]
      (IntermediateField.adjoin ℚ_[p] ({z n} : Set M)) = p^n*(p-1)) :
    CyclotomicTower p (actualLocalCyclotomicCharacter p (K := K) (M := M)) where
  roots := z
  primitive := hz
  degree := hd
  fixesRoots g hg n := actual_character_one_fixes_primitive p g hg n (z n) (hz n)

/-- The actual root-generated local field degree, directly from the
Paper I prime-power Eisenstein proof. This avoids the auxiliary global
number field, its chosen prime, and the completion typeclass bridge.
It is independent of the longer Module46 completion comparison. -/
theorem actual_local_root_degree_paperI
    (n : ℕ) (z : M) (hz : IsPrimitiveRoot z (p^(n+1))) :
    Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({z} : Set M)) =
      p^n*(p-1) := by
  letI : NeZero (p^(n+1)) :=
    ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let R := IntermediateField.adjoin ℚ_[p] ({z} : Set M)
  letI : IsCyclotomicExtension {p^(n+1)} ℚ_[p] R :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      (n := p^(n+1)) (K := ℚ_[p]) (L := M) R hz).2 rfl
  have h := IsCyclotomicExtension.finrank R
    (Polynomial.PaperIReuse.cyclotomic_prime_pow_irreducible_padic p n)
  change Module.finrank ℚ_[p] R = (p^(n+1)).totient at h
  rw [Nat.totient_prime_pow_succ (Fact.out : Nat.Prime p)] at h
  exact h

/-- Construct the actual cyclotomic tower from the reused Paper I
Eisenstein theorem, without an independent degree hypothesis. -/
def actualTowerFromPaperI
    [∀ n, HasEnoughRootsOfUnity M (p^n)]
    (z : ℕ → M)
    (hz : ∀ n, IsPrimitiveRoot (z n) (p^(n+1))) :
    CyclotomicTower p (actualLocalCyclotomicCharacter p (K := K) (M := M)) :=
  actualTowerOfRootDegrees p z hz
    (fun n => actual_local_root_degree_paperI p n (z n) (hz n))

/-- Compatibility name retained for existing callers. The original
completion degree theorem remains independently in Module46; this
tower uses the shorter Paper I proof of the same actual field degree. -/
def actualTowerFromCompletionDegrees
    [∀ n, HasEnoughRootsOfUnity M (p^n)]
    (z : ℕ → M)
    (hz : ∀ n, IsPrimitiveRoot (z n) (p^(n+1))) :
    CyclotomicTower p (actualLocalCyclotomicCharacter p (K := K) (M := M)) :=
  actualTowerFromPaperI p z hz

end ActualCyclotomic

section PrimitiveGenerator
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Once the symmetric deck operator has been identified, every
polynomial in it commutes with an operator commuting with it.
This is the algebraic generation step in prop:RM-algebraic. -/
theorem commute_polynomial_in_generator
    (S T : Module.End F V) (h : Commute S T) (P : Polynomial F) :
    Commute S (P.eval₂ (algebraMap F (Module.End F V)) T) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.eval₂_add]
    exact hP.add_right hQ
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    have hc : Commute S (algebraMap F (Module.End F V) a) :=
      (Algebra.commutes a S).symm
    exact hc.mul_right (h.pow_right n)

end PrimitiveGenerator
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.latticeResidue_kernel
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.latticeQuotientCoordinates_transition
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.rationalizeCompletedLattice
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.padicResidueLimitEquiv
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actualTowerOfRootDegrees
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.commute_polynomial_in_generator

#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.padicResidues_compatible_of_succ
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.periodCompletionCoordinates
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.periodCompletion_smul_reduce
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.completedLatticeTensorEquiv
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.completedLatticeRationalEquiv


/-! Primitive factor correspondence on the actual geometric Tate groups.
The algebraic inclusion and the cleared-denominator projection must be
provided by the earlier manuscript Jacobian/primitive-image construction.
The image/range deduction below is proved rather than postulated. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2048

section PrimitiveImage
variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {p : ℕ} [Fact (Nat.Prime p)]

/-- Actual group-scheme morphisms between two abelian varieties induce
additive maps on their common geometric points. -/
def algebraicPointsBetween (A B : AbelianVarietyData K)
    (f : A.G ⟶ B.G) :
    GeometricPoints (M := M) A.G →+ GeometricPoints (M := M) B.G where
  toFun x := Additive.ofMul (x.toMul ≫ f.hom.hom.hom)
  map_zero' := by
    change (1 : PointSource (K := K) (M := M) ⟶ A.G.X) ≫
      f.hom.hom.hom = (1 : PointSource (K := K) (M := M) ⟶ B.G.X)
    exact MonObj.one_comp _
  map_add' x y := by
    change (x.toMul * y.toMul) ≫ f.hom.hom.hom =
      (x.toMul ≫ f.hom.hom.hom) * (y.toMul ≫ f.hom.hom.hom)
    exact MonObj.mul_comp _ _ _

theorem geometric_points_between_natural (A B : AbelianVarietyData K)
    (f : A.G ⟶ B.G) (g : M ≃ₐ[K] M)
    (x : GeometricPoints (M := M) A.G) :
    galoisPoints B g (algebraicPointsBetween A B f x) =
      algebraicPointsBetween A B f (galoisPoints A g x) := by
  change galoisPointSource g ≫ (x.toMul ≫ f.hom.hom.hom) =
    (galoisPointSource g ≫ x.toMul) ≫ f.hom.hom.hom
  exact (Category.assoc _ _ _).symm

abbrev GeometricTate (A : AbelianVarietyData K) :=
  Module88.TateGroup (GeometricPoints (M := M) A.G) p

def integralGeometricTateMap (A B : AbelianVarietyData K)
    (f : A.G ⟶ B.G)
    [Module ℤ_[p] (GeometricTate (M := M) (p := p) A)]
    [Module ℤ_[p] (GeometricTate (M := M) (p := p) B)]
    (hf : ∀ (a : ℤ_[p]) (x : GeometricTate (M := M) (p := p) A),
      Module88.tateMap (algebraicPointsBetween A B f) p (a • x) =
        a • Module88.tateMap (algebraicPointsBetween A B f) p x) :
    GeometricTate (M := M) (p := p) A →ₗ[ℤ_[p]]
      GeometricTate (M := M) (p := p) B where
  toFun := Module88.tateMap (algebraicPointsBetween A B f) p
  map_add' := map_add _
  map_smul' := hf

abbrev GeometricRationalTate (A : AbelianVarietyData K)
    [Module ℤ_[p] (GeometricTate (M := M) (p := p) A)] :=
  ℚ_[p] ⊗[ℤ_[p]] GeometricTate (M := M) (p := p) A

def rationalGeometricTateMap (A B : AbelianVarietyData K)
    (f : A.G ⟶ B.G)
    [Module ℤ_[p] (GeometricTate (M := M) (p := p) A)]
    [Module ℤ_[p] (GeometricTate (M := M) (p := p) B)]
    (hf : ∀ (a : ℤ_[p]) (x : GeometricTate (M := M) (p := p) A),
      Module88.tateMap (algebraicPointsBetween A B f) p (a • x) =
        a • Module88.tateMap (algebraicPointsBetween A B f) p x) :
    GeometricRationalTate (M := M) (p := p) A →ₗ[ℚ_[p]]
      GeometricRationalTate (M := M) (p := p) B :=
  (integralGeometricTateMap A B f hf).baseChange ℚ_[p]

/-- A split rational inclusion has exactly the image of its projector.
The proof is applied below to rationalized actual algebraic morphisms. -/
theorem split_projector_range {F X W : Type*}
    [Field F] [AddCommGroup X] [AddCommGroup W] [Module F X] [Module F W]
    (i : X →ₗ[F] W) (q : W →ₗ[F] X) (hq : q.comp i = LinearMap.id) :
    Function.Injective i ∧ (i.comp q).range = i.range ∧
      (i.comp q).comp (i.comp q) = i.comp q := by
  have hleft : ∀ x, q (i x) = x := fun x => LinearMap.congr_fun hq x
  have hi : Function.Injective i := by
    intro x y h
    rw [← hleft x, ← hleft y, h]
  refine ⟨hi, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨q v, hv⟩
    · rintro ⟨x, hx⟩
      refine ⟨i x, ?_⟩
      change i (q (i x)) = y
      rw [hleft, hx]
  · apply LinearMap.ext
    intro v
    change i (q (i (q v))) = i (q v)
    rw [hleft]

/-- On the actual rational Tate modules the primitive projector gives
the image of the algebraic primitive factor inclusion. Here e is the
manuscript's projector polynomial evaluated at the symmetric deck
operator on the Jacobian. The equality with the cleared geometric
projection and its normalization must come from prop:RM-algebraic and
the earlier primitive image construction, not from an arbitrary
linear subspace. -/
theorem primitive_tate_image_of_actual_maps
    (J B : AbelianVarietyData K)
    [Module ℤ_[p] (GeometricTate (M := M) (p := p) J)]
    [Module ℤ_[p] (GeometricTate (M := M) (p := p) B)]
    (i : B.G ⟶ J.G) (q : J.G ⟶ B.G) (symDeck : J.G ⟶ J.G)
    (hi : ∀ (a : ℤ_[p]) (x : GeometricTate (M := M) (p := p) B),
      Module88.tateMap (algebraicPointsBetween B J i) p (a • x) =
        a • Module88.tateMap (algebraicPointsBetween B J i) p x)
    (hq : ∀ (a : ℤ_[p]) (x : GeometricTate (M := M) (p := p) J),
      Module88.tateMap (algebraicPointsBetween J B q) p (a • x) =
        a • Module88.tateMap (algebraicPointsBetween J B q) p x)
    (ht : ∀ (a : ℤ_[p]) (x : GeometricTate (M := M) (p := p) J),
      Module88.tateMap (algebraicPointsBetween J J symDeck) p (a • x) =
        a • Module88.tateMap (algebraicPointsBetween J J symDeck) p x)
    (c : ℚ_[p]) (e : Polynomial ℚ_[p])
    (hleft : (c • rationalGeometricTateMap J B q hq).comp
        (rationalGeometricTateMap B J i hi) = LinearMap.id)
    (hproj : e.eval₂
        (algebraMap ℚ_[p] (Module.End ℚ_[p]
          (GeometricRationalTate (M := M) (p := p) J)))
        (rationalGeometricTateMap J J symDeck ht) =
      (rationalGeometricTateMap B J i hi).comp
        (c • rationalGeometricTateMap J B q hq)) :
    Function.Injective (rationalGeometricTateMap B J i hi) ∧
      (e.eval₂ (algebraMap ℚ_[p] (Module.End ℚ_[p]
          (GeometricRationalTate (M := M) (p := p) J)))
          (rationalGeometricTateMap J J symDeck ht)).range =
        (rationalGeometricTateMap B J i hi).range := by
  rw [hproj]
  exact ⟨(split_projector_range _ _ hleft).1,
    (split_projector_range _ _ hleft).2.1⟩

end PrimitiveImage
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.geometric_points_between_natural
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.rationalGeometricTateMap
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.split_projector_range
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.primitive_tate_image_of_actual_maps

#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actualTowerFromCompletionDegrees

#print axioms Polynomial.PaperIReuse.cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt_padic
#print axioms Polynomial.PaperIReuse.cyclotomic_prime_pow_irreducible_padic
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actual_local_root_degree_paperI
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actualTowerFromPaperI

/-! Canonical inverse-limit scalars, adapted from Paper I
HilbertModularity/Algebra/TateModule.lean, commit
30039f342690da7b4a9c34295105beee8eaee81e (assembled by AxiomProver).
Unlike the original implementation, the carrier is exactly Module87.compatible,
so the existing Raynaud maps and proofs are retained without a change of objects. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open scoped TensorProduct
open PaperIIClean.Manuscript.RaynaudNaturality
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 2048

section CanonicalLimit
variable (p : ℕ) [Fact (Nat.Prime p)]
variable {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
variable [∀ n, Module (ZMod (p^n)) (A n)] [∀ n, Module (ZMod (p^n)) (B n)]

/-- Finite-level scalar action by reduction of p-adic integers, as in Paper I. -/
local instance levelPadic (n : ℕ) : Module ℤ_[p] (A n) :=
  Module.compHom (A n) (PadicInt.toZModPow n)

/-- The Paper I transition-linearity argument works for every additive transition,
not only multiplication by p on torsion points. -/
theorem residue_transition_smul (t : ∀ n, A (n+1) →+ A n)
    (n : ℕ) (r : ℤ_[p]) (x : A (n+1)) :
    t n (r • x) = r • t n x := by
  change t n (r.toZModPow (n+1) • x) = r.toZModPow n • t n x
  have h : ((r.toZModPow (n+1)).val : ZMod (p^n)) = r.toZModPow n := by
    rw [← ZMod.cast_eq_val]
    exact PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n) r
  rw [← h, ← ZMod.natCast_zmod_val (r.toZModPow (n+1))]
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul]
  rw [ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]

def canonicalLimitSubmodule (t : ∀ n, A (n+1) →+ A n) :
    Submodule ℤ_[p] (∀ n, A n) where
  carrier := {x | ∀ n, t n (x (n+1)) = x n}
  zero_mem' := by intro n; exact map_zero (t n)
  add_mem' := by
    intro x y hx hy n
    change t n (x (n+1) + y (n+1)) = x n + y n
    rw [map_add, hx n, hy n]
  smul_mem' := by
    intro r x hx n
    change t n (r • x (n+1)) = r • x n
    rw [residue_transition_smul p t, hx n]

def canonicalLimitCoordinates (t : ∀ n, A (n+1) →+ A n) :
    Module87.compatible t ≃+ canonicalLimitSubmodule p t where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def canonicalLimitModule (t : ∀ n, A (n+1) →+ A n) :
    Module ℤ_[p] (Module87.compatible t) :=
  (canonicalLimitCoordinates p t).module ℤ_[p]

theorem canonicalLimit_smul_eval (t : ∀ n, A (n+1) →+ A n)
    (r : ℤ_[p]) (x : Module87.compatible t) (n : ℕ) :
    letI := canonicalLimitModule p t
    (r • x).val n = r.toZModPow n • x.val n := rfl

/-- Every compatible family of additive maps is automatically linear for
the canonical scalar actions. -/
theorem canonicalLimitMap_smul
    (t : ∀ n, A (n+1) →+ A n) (s : ∀ n, B (n+1) →+ B n)
    (f : ∀ n, A n →+ B n)
    (hf : ∀ n x, s n (f (n+1) x) = f n (t n x))
    (r : ℤ_[p]) (x : Module87.compatible t) :
    letI := canonicalLimitModule p t
    letI := canonicalLimitModule p s
    Module87.limitMap t s f hf (r • x) =
      r • Module87.limitMap t s f hf x := by
  letI := canonicalLimitModule p t
  letI := canonicalLimitModule p s
  apply Subtype.ext
  funext n
  change f n ((r • x).val n) = (r • Module87.limitMap t s f hf x).val n
  rw [canonicalLimit_smul_eval, canonicalLimit_smul_eval]
  exact ZMod.map_smul (f n) _ _

end CanonicalLimit

section CanonicalTate
variable (p : ℕ) [Fact (Nat.Prime p)]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

local instance torsionResidueModule (n : ℕ) :
    Module (ZMod (p^n)) (Module56.torsion A (p^n)) :=
  AddCommGroup.zmodModule (by
    intro x
    apply Subtype.ext
    exact x.property)

local instance periodResidueModule (Y : AddSubgroup A) (n : ℕ) :
    Module (ZMod (p^n)) (Y ⧸ Module56.multiples Y (p^n)) :=
  QuotientAddGroup.zmodModule (fun x => ⟨x, rfl⟩)

/-- Same Tate inverse limit as the already verified Raynaud sequence. -/
def canonicalTateModule (A : Type*) [AddCommGroup A] :
    Module ℤ_[p] (Module88.TateGroup A p) :=
  canonicalLimitModule p (A := fun n => ↥(Module56.torsion A (p^n)))
    (Module88.torsionTransition A p)

def canonicalPeriodModule (Y : AddSubgroup A) :
    Module ℤ_[p] (Module88.PeriodCompletion Y p) :=
  canonicalLimitModule p (A := fun n => Y ⧸ Module56.multiples Y (p^n))
    (Module88.periodTransition Y p)

theorem canonicalTateMap_smul (f : A →+ B)
    (r : ℤ_[p]) (x : Module88.TateGroup A p) :
    letI := canonicalTateModule p A
    letI := canonicalTateModule p B
    Module88.tateMap f p (r • x) = r • Module88.tateMap f p x := by
  exact canonicalLimitMap_smul p
    (A := fun n => ↥(Module56.torsion A (p^n)))
    (B := fun n => ↥(Module56.torsion B (p^n)))
    (Module88.torsionTransition A p) (Module88.torsionTransition B p)
    (fun n => Module56.torsionMap f (p^n)) (Module88.torsionMap_transition f p) r x

theorem canonicalPeriodMap_smul (f : A →+ B) (Y : AddSubgroup A)
    (hk : ∀ t, f t = 0 ↔ t ∈ Y) (hs : Function.Surjective f)
    (r : ℤ_[p]) (x : Module88.TateGroup B p) :
    letI := canonicalTateModule p B
    letI := canonicalPeriodModule p Y
    Module88.periodMap f Y hk hs p (r • x) =
      r • Module88.periodMap f Y hk hs p x := by
  exact canonicalLimitMap_smul p
    (A := fun n => ↥(Module56.torsion B (p^n)))
    (B := fun n => Y ⧸ Module56.multiples Y (p^n))
    (Module88.torsionTransition B p) (Module88.periodTransition Y p)
    (fun n => Module56.boundaryHom f Y hk hs (p^n))
    (Module88.boundary_transition f Y hk hs p) r x

theorem canonicalTateAction_smul (f : A →+ A)
    (r : ℤ_[p]) (x : Module88.TateGroup A p) :
    letI := canonicalTateModule p A
    tateAction f p (r • x) = r • tateAction f p x := by
  exact canonicalTateMap_smul p f r x

/-- The basis-coordinate comparison is linear for the canonical period
module, not just a module transported from a chosen basis. -/
def canonicalPeriodCoordinates (Y : AddSubgroup A)
    {d : ℕ} (b : Module.Basis (Fin d) ℤ Y) :
    letI := canonicalPeriodModule p Y
    Module88.PeriodCompletion Y p ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) := by
  letI := canonicalPeriodModule p Y
  refine { periodCompletionCoordinates Y b p with map_smul' := ?_ }
  intro r x
  funext i
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  change PadicInt.toZModPow n (periodCompletionCoordinates Y b p (r • x) i) =
    PadicInt.toZModPow n (r * periodCompletionCoordinates Y b p x i)
  rw [map_mul, periodCompletionCoordinates_reduce, periodCompletionCoordinates_reduce]
  have he := canonicalLimit_smul_eval p
    (A := fun j => Y ⧸ Module56.multiples Y (p^j))
    (Module88.periodTransition Y p) r x n
  change (r • x).val n = r.toZModPow n • x.val n at he
  rw [he]
  exact congrFun (ZMod.map_smul (latticeQuotientCoordinates Y b (p^n))
    (r.toZModPow n) (x.val n)) i

def canonicalCompletedLatticeRationalEquiv (Y : AddSubgroup A)
    {d : ℕ} (b : Module.Basis (Fin d) ℤ Y) :
    letI := canonicalPeriodModule p Y
    (ℚ_[p] ⊗[ℤ_[p]] Module88.PeriodCompletion Y p) ≃ₗ[ℚ_[p]]
      (ℚ_[p] ⊗[ℤ] Y) :=
  letI := canonicalPeriodModule p Y
  rationalizeCompletedLattice Y
    ((canonicalPeriodCoordinates p Y b).trans (b.baseChange ℤ_[p]).equivFun.symm)

end CanonicalTate
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalLimitModule
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalTateMap_smul
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalPeriodMap_smul
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalTateAction_smul
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalCompletedLatticeRationalEquiv

/-! Canonical comparison on the actual geometric groups. The functorial
composition argument is adapted from Paper I Algebra/TateModule/Endomorphism.lean.
We keep the actual geometric splitting and RM field identification distinct
from the linear-algebra consequences proved here. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.RaynaudNaturality
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 2048

section CanonicalMaps
variable (p : ℕ) [Fact (Nat.Prime p)]
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def canonicalIntegralMap (f : A →+ B) :
    letI := canonicalTateModule p A
    letI := canonicalTateModule p B
    Module88.TateGroup A p →ₗ[ℤ_[p]] Module88.TateGroup B p := by
  letI := canonicalTateModule p A
  letI := canonicalTateModule p B
  exact { Module88.tateMap f p with map_smul' := canonicalTateMap_smul p f }

def canonicalRationalMap (f : A →+ B) :
    letI := canonicalTateModule p A
    letI := canonicalTateModule p B
    (ℚ_[p] ⊗[ℤ_[p]] Module88.TateGroup A p) →ₗ[ℚ_[p]]
      (ℚ_[p] ⊗[ℤ_[p]] Module88.TateGroup B p) :=
  letI := canonicalTateModule p A
  letI := canonicalTateModule p B
  (canonicalIntegralMap p f).baseChange ℚ_[p]

theorem canonicalIntegralMap_comp (f : A →+ B) (g : B →+ C) :
    letI := canonicalTateModule p A
    letI := canonicalTateModule p B
    letI := canonicalTateModule p C
    canonicalIntegralMap p (g.comp f) =
      (canonicalIntegralMap p g).comp (canonicalIntegralMap p f) := by
  letI := canonicalTateModule p A
  letI := canonicalTateModule p B
  letI := canonicalTateModule p C
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  apply Subtype.ext
  rfl

theorem canonicalRationalMap_comp (f : A →+ B) (g : B →+ C) :
    letI := canonicalTateModule p A
    letI := canonicalTateModule p B
    letI := canonicalTateModule p C
    canonicalRationalMap p (g.comp f) =
      (canonicalRationalMap p g).comp (canonicalRationalMap p f) := by
  letI := canonicalTateModule p A
  letI := canonicalTateModule p B
  letI := canonicalTateModule p C
  change (canonicalIntegralMap p (g.comp f)).baseChange ℚ_[p] =
    ((canonicalIntegralMap p g).baseChange ℚ_[p]).comp
      ((canonicalIntegralMap p f).baseChange ℚ_[p])
  rw [canonicalIntegralMap_comp, LinearMap.baseChange_comp]

/-- Clearing a geometric isogeny denominator yields multiplication by the
same integer on the actual rational Tate module, not a chosen linear map. -/
theorem canonicalRationalMap_mul (f : A →+ A) (m : ℕ)
    (hf : ∀ x, f x = m • x) :
    letI := canonicalTateModule p A
    canonicalRationalMap p f = (m : ℚ_[p]) • LinearMap.id := by
  letI := canonicalTateModule p A
  have hi : canonicalIntegralMap p f = m • LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    apply Subtype.ext
    exact hf (x.val n : A)
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    change a ⊗ₜ[ℤ_[p]] (canonicalIntegralMap p f v) =
      (m : ℚ_[p]) • (a ⊗ₜ[ℤ_[p]] v)
    rw [hi]
    change a ⊗ₜ[ℤ_[p]] (m • v) = _
    rw [Nat.cast_smul_eq_nsmul]
    exact map_nsmul (TensorProduct.mk ℤ_[p] ℚ_[p] (Module88.TateGroup A p) a) m v
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem canonical_normalized_split (i : A →+ B) (q : B →+ A)
    (m : ℕ) (hm : m ≠ 0) (h : ∀ x, q (i x) = m • x) :
    letI := canonicalTateModule p A
    letI := canonicalTateModule p B
    (((m : ℚ_[p])⁻¹ • canonicalRationalMap p q).comp
      (canonicalRationalMap p i)) = LinearMap.id := by
  letI := canonicalTateModule p A
  letI := canonicalTateModule p B
  have hc := canonicalRationalMap_comp p i q
  have hmul := canonicalRationalMap_mul p (q.comp i) m h
  have hq : (canonicalRationalMap p q).comp (canonicalRationalMap p i) =
      (m : ℚ_[p]) • LinearMap.id := hc.symm.trans hmul
  have hm' : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm
  apply LinearMap.ext
  intro x
  change (m : ℚ_[p])⁻¹ • (canonicalRationalMap p q (canonicalRationalMap p i x)) = x
  have hx : canonicalRationalMap p q (canonicalRationalMap p i x) =
      (m : ℚ_[p]) • x := LinearMap.congr_fun hq x
  rw [hx, smul_smul, inv_mul_cancel₀ hm', one_smul]

end CanonicalMaps

section CanonicalGeometry
variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {p : ℕ} [Fact (Nat.Prime p)]

/-- The maps are induced by genuine algebraic group morphisms. Their
linearity is proved by the canonical inverse-limit construction. -/
def canonicalGeometricMap (A B : AbelianVarietyData K) (f : A.G ⟶ B.G) :
    letI := canonicalTateModule p (GeometricPoints (M := M) A.G)
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    GeometricRationalTate (M := M) (p := p) A →ₗ[ℚ_[p]]
      GeometricRationalTate (M := M) (p := p) B :=
  canonicalRationalMap p (algebraicPointsBetween (M := M) A B f)

/-- Normalized projection onto the primitive factor, provided the actual
geometric inclusion and projection satisfy the cleared splitting identity.
The rational splitting is a consequence, not a separate hypothesis. -/
theorem canonical_primitive_split
    (J B : AbelianVarietyData K) (i : B.G ⟶ J.G) (q : J.G ⟶ B.G)
    (m : ℕ) (hm : m ≠ 0)
    (h : ∀ x : GeometricPoints (M := M) B.G,
      algebraicPointsBetween J B q (algebraicPointsBetween B J i x) = m • x) :
    letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    Function.Injective (canonicalGeometricMap (M := M) (p := p) B J i) ∧
      ((canonicalGeometricMap (M := M) (p := p) B J i).comp
        ((m : ℚ_[p])⁻¹ • canonicalGeometricMap (M := M) (p := p) J B q)).range =
      (canonicalGeometricMap (M := M) (p := p) B J i).range := by
  letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  have hleft := canonical_normalized_split p
    (algebraicPointsBetween (M := M) B J i)
    (algebraicPointsBetween (M := M) J B q) m hm h
  exact ⟨(split_projector_range _ _ hleft).1, (split_projector_range _ _ hleft).2.1⟩

/-- Canonical integral and rational period maps on the same uniformization.
No separate p-adic module or map-linearity hypothesis remains. -/
theorem canonical_rational_period_exact
    {B : AbelianVarietyData K} {L : IntermediateField K M}
    (U : UniformizationPoints B L p) :
    letI := canonicalTateModule p (GeometricPoints (M := M) U.torus)
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    letI := canonicalPeriodModule p U.lattice
    let hi := canonicalTateMap_smul p U.quotient
    let hq := canonicalPeriodMap_smul p U.quotient U.lattice U.quotientKer U.quotientSurj
    let e := canonicalCompletedLatticeRationalEquiv p U.lattice U.latticeBasis
    Function.Injective ((integralToricLinear U hi).baseChange ℚ_[p]) ∧
      Function.Exact ((integralToricLinear U hi).baseChange ℚ_[p])
        (rationalPeriodToLattice U hq e) ∧
      Function.Surjective (rationalPeriodToLattice U hq e) := by
  letI := canonicalTateModule p (GeometricPoints (M := M) U.torus)
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  letI := canonicalPeriodModule p U.lattice
  exact rational_period_lattice_exact U
    (canonicalTateMap_smul p U.quotient)
    (canonicalPeriodMap_smul p U.quotient U.lattice U.quotientKer U.quotientSurj)
    (canonicalCompletedLatticeRationalEquiv p U.lattice U.latticeBasis)

end CanonicalGeometry
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalRationalMap_comp
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonical_normalized_split
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonical_primitive_split
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonical_rational_period_exact

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 2048
section CanonicalRM
variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {p : ℕ} [Fact (Nat.Prime p)]

/-- On the actual rational Tate module, algebraic K-endomorphisms commute
with the actual Galois point action. Linearity follows from the Paper I
canonical scalar construction, not an additional assumption. -/
theorem canonical_geometric_generator_commutes
    (B : AbelianVarietyData K) (g : M ≃ₐ[K] M) (T : B.G ⟶ B.G) :
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    Commute (canonicalRationalMap p (galoisPoints B g))
      (canonicalRationalMap p (algebraicPoints (M := M) B T)) := by
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  let a := galoisPoints B g
  let b := algebraicPoints (M := M) B T
  have h : a.comp b = b.comp a := by
    apply AddMonoidHom.ext
    intro x
    exact geometric_points_commute B g T x
  change (canonicalRationalMap p a).comp (canonicalRationalMap p b) =
    (canonicalRationalMap p b).comp (canonicalRationalMap p a)
  rw [← canonicalRationalMap_comp, ← canonicalRationalMap_comp, h]

/-- Proposition RM-algebraic identifies the RM field with the rational
algebra generated by the actual symmetric deck endomorphism on B.
Once this geometric generation has been established, the induced RM
operators commute with the actual Galois action without a separate
commutation or Tate-linearity premise. -/
theorem canonical_rm_polynomial_commutes
    (B : AbelianVarietyData K) (T : B.G ⟶ B.G) (g : M ≃ₐ[K] M)
    (P : Polynomial ℚ_[p]) :
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    Commute (canonicalRationalMap p (galoisPoints B g))
      (P.eval₂ (algebraMap ℚ_[p] (Module.End ℚ_[p]
        (GeometricRationalTate (M := M) (p := p) B)))
        (canonicalRationalMap p (algebraicPoints (M := M) B T))) := by
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  exact commute_polynomial_in_generator _ _
    (canonical_geometric_generator_commutes (p := p) B g T) P

end CanonicalRM
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonical_geometric_generator_commutes
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonical_rm_polynomial_commutes
