import PaperIIClean.RaynaudDescent
import PaperIIClean.RaynaudTorsionAlgebra
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
Paper II (2026-11-24), def:DO, lem:Y-rankone, lem:Y-HT0, prop:DO,
lem:local-weightzero, lem:pro-p-removal, lem:lattice-ordinary-ordering,
prop:SWcheck, cor:V-auto.

Algebraic parts only: a split rank-one quotient, its reduction, residual
ordering, character removal, finite image, and labelled weight arithmetic.
No p-adic Hodge comparison, local reciprocity, or modularity lifting is
asserted. All hypotheses of the abstract results are explicit.
-/

namespace PaperIIClean.Module14

section SplitQuotient

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A lift of 1 splits a linear map onto the coefficient ring. -/
theorem rank_one_section (q : V →ₗ[R] R) (s : V) (hs : q s = 1)
    (a : R) : q (a • s) = a := by
  rw [map_smul, hs, smul_eq_mul, mul_one]

/-- Surjectivity of the rank-one quotient follows from the section. -/
theorem rank_one_surjective (q : V →ₗ[R] R) (s : V) (hs : q s = 1) :
    Function.Surjective q := by
  intro a
  exact ⟨a • s, rank_one_section q s hs a⟩

/-- The residual vector after subtracting the section lies in the kernel. -/
theorem rank_one_kernel_component (q : V →ₗ[R] R) (s : V)
    (hs : q s = 1) (v : V) : q (v - q v • s) = 0 := by
  rw [map_sub, rank_one_section q s hs, sub_self]

/-- Every vector is the sum of a kernel vector and a multiple of the section. -/
theorem rank_one_decomposition (q : V →ₗ[R] R) (s : V)
    (hs : q s = 1) (v : V) : ∃ u : V, q u = 0 ∧ v = u + q v • s := by
  refine ⟨v - q v • s, rank_one_kernel_component q s hs v, ?_⟩
  abel

/-- The scalar coordinate of any such decomposition is forced. -/
theorem rank_one_coordinate_unique (q : V →ₗ[R] R) (s u v : V)
    (hs : q s = 1) (hu : q u = 0) (a : R) (hv : v = u + a • s) :
    a = q v := by
  rw [hv, map_add, hu, rank_one_section q s hs, zero_add]

/-- A vector simultaneously in the kernel and the section line is zero. -/
theorem rank_one_intersection_zero (q : V →ₗ[R] R) (s : V)
    (hs : q s = 1) (a : R) (ha : q (a • s) = 0) : a • s = 0 := by
  rw [rank_one_section q s hs] at ha
  rw [ha, zero_smul]

/-- An equivariant quotient has an invariant kernel. -/
theorem ordinary_kernel_stable (q : V →ₗ[R] R) (f : V →ₗ[R] V)
    (psi : R) (hf : ∀ v, q (f v) = psi * q v) (v : V) (hv : q v = 0) :
    q (f v) = 0 := by
  rw [hf, hv, mul_zero]

/-- An equivariant action on a lift of 1 has the asserted quotient scalar. -/
theorem quotient_character_value (q : V →ₗ[R] R) (f : V →ₗ[R] V)
    (s : V) (hs : q s = 1) (psi : R)
    (hf : ∀ v, q (f v) = psi * q v) : q (f s) = psi := by
  rw [hf, hs, mul_one]

end SplitQuotient

section FieldQuotient

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A nonzero linear functional onto a field has a normalized section. -/
theorem field_quotient_section (q : V →ₗ[K] K) (v : V) (hv : q v ≠ 0) :
    ∃ s : V, q s = 1 := by
  refine ⟨(q v)⁻¹ • v, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]

/-- A nonzero functional is surjective, without assuming a splitting. -/
theorem field_quotient_surjective (q : V →ₗ[K] K) (v : V) (hv : q v ≠ 0) :
    Function.Surjective q := by
  obtain ⟨s, hs⟩ := field_quotient_section q v hv
  exact rank_one_surjective q s hs

end FieldQuotient

section Descent

variable {K G V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

/-- A smaller splitting subgroup gives the same eigenspace provided it
still has a trivial quotient and a nontrivial cyclotomic character.
This uses the actual eigenspace identification from Module 13. -/
theorem splitting_eigenspace_independent (rho : G → V →ₗ[K] V)
    (H J : Set G) (chi : G → K) (q : V →ₗ[K] W)
    (hkerH : ∀ v, q v = 0 → ∀ h ∈ H, rho h v = chi h • v)
    (hkerJ : ∀ v, q v = 0 → ∀ h ∈ J, rho h v = chi h • v)
    (hquotH : ∀ h ∈ H, ∀ v, q (rho h v) = q v)
    (hquotJ : ∀ h ∈ J, ∀ v, q (rho h v) = q v)
    (hntH : ∃ h ∈ H, chi h ≠ 1) (hntJ : ∃ h ∈ J, chi h ≠ 1) :
    Module13.characterSubspace rho H chi = Module13.characterSubspace rho J chi := by
  calc
    _ = q.ker := (Module13.kernel_eq_characterSubspace rho H chi q hkerH hquotH hntH).symm
    _ = _ := Module13.kernel_eq_characterSubspace rho J chi q hkerJ hquotJ hntJ

end Descent

section Reduction

variable {R k : Type*} [CommRing R] [Field k]

/-- A normalized quotient functional remains normalized after reduction. -/
theorem reduced_section (f : R →+* k) (a b x y : R)
    (h : a*x+b*y = 1) : f a*f x+f b*f y = 1 := by
  simpa only [map_add, map_mul, map_one] using congrArg f h

/-- A normalized two-coordinate quotient over the residue field is onto. -/
theorem reduced_quotient_surjective (f : R →+* k) (a b x y : R)
    (h : a*x+b*y = 1) :
    Function.Surjective (fun z : k × k => f a*z.1+f b*z.2) := by
  intro t
  refine ⟨(t*f x,t*f y), ?_⟩
  calc
    f a*(t*f x)+f b*(t*f y) = t*(f a*f x+f b*f y) := by ring
    _ = t := by rw [reduced_section f a b x y h, mul_one]

/-- Reduction preserves both coefficient equations for an equivariant
quotient of an upper-triangular two-dimensional action. -/
theorem reduce_quotient_equations (f : R →+* k) (a b u v w psi : R)
    (h1 : a*u = psi*a) (h2 : a*v+b*w = psi*b) :
    f a*f u = f psi*f a ∧ f a*f v+f b*f w = f psi*f b := by
  constructor
  · simpa only [map_mul] using congrArg f h1
  · simpa only [map_mul, map_add] using congrArg f h2

end Reduction

section ResidualOrdering

variable {k : Type*} [Field k]

/-- A nonzero equivariant functional on a triangular representation
selects one of the two characters, uniformly for every group element. -/
theorem residual_quotient_ordering {G : Type*} (a b : k)
    (u v w psi : G → k) (hn : a ≠ 0 ∨ b ≠ 0)
    (h1 : ∀ g, a*u g = psi g*a)
    (h2 : ∀ g, a*v g+b*w g = psi g*b) : psi = u ∨ psi = w := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hn.resolve_left (fun h => h ha)
    right
    funext g
    have he := h2 g
    rw [ha, zero_mul, zero_add] at he
    apply mul_right_cancel₀ hb
    calc
      psi g*b = b*w g := he.symm
      _ = w g*b := mul_comm _ _
  · left
    funext g
    apply mul_right_cancel₀ ha
    calc
      psi g*a = a*u g := (h1 g).symm
      _ = u g*a := mul_comm _ _
omit [Field k] in
/-- Distinct residual characters give an unambiguous ordering. -/
theorem residual_ordering_unique {G : Type*} (u w psi : G → k)
    (hd : u ≠ w) (h : psi = u ∨ psi = w) :
    (psi = u ∧ psi ≠ w) ∨ (psi = w ∧ psi ≠ u) := by
  rcases h with h | h
  · exact Or.inl ⟨h, fun e => hd (h.symm.trans e)⟩
  · exact Or.inr ⟨h, fun e => hd (e.symm.trans h)⟩

/-- Normalization before reduction gives a nonzero residue functional. -/
theorem reduced_functional_nonzero {R : Type*} [CommRing R]
    (f : R →+* k) (a b x y : R) (h : a*x+b*y = 1) :
    f a ≠ 0 ∨ f b ≠ 0 := by
  by_cases ha : f a = 0
  · right
    intro hb
    have he := reduced_section f a b x y h
    rw [ha, hb, zero_mul, zero_mul, zero_add] at he
    exact zero_ne_one he
  · exact Or.inl ha

/-- A split integral quotient selects one of the two residual characters. -/
theorem integral_residual_ordering {R G : Type*} [CommRing R]
    (f : R →+* k) (a b x y : R) (u v w psi : G → R)
    (hs : a*x+b*y = 1) (h1 : ∀ g, a*u g = psi g*a)
    (h2 : ∀ g, a*v g+b*w g = psi g*b) :
    (fun g => f (psi g)) = (fun g => f (u g)) ∨
    (fun g => f (psi g)) = (fun g => f (w g)) := by
  apply residual_quotient_ordering (f a) (f b)
    (fun g => f (u g)) (fun g => f (v g)) (fun g => f (w g))
    (fun g => f (psi g)) (reduced_functional_nonzero f a b x y hs)
  · intro g
    exact (reduce_quotient_equations f a b (u g) (v g) (w g) (psi g) (h1 g) (h2 g)).1
  · intro g
    exact (reduce_quotient_equations f a b (u g) (v g) (w g) (psi g) (h1 g) (h2 g)).2

end ResidualOrdering

section CharacterRemoval

variable {G U : Type*} [Group G] [CommGroup U]

/-- The product with the inverse lift is again a group character. -/
def removeCharacter (psi lift : G →* U) : G →* U where
  toFun g := psi g * (lift g)⁻¹
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, mul_inv_rev]
    ac_rfl

/-- Removing a lift with the same reduction produces a character in the
kernel of the reduction homomorphism. -/
theorem removal_reduces_to_one {F : Type*} [Group F]
    (red : U →* F) (psi lift : G →* U)
    (h : ∀ g, red (psi g) = red (lift g)) (g : G) :
    red (removeCharacter psi lift g) = 1 := by
  change red (psi g * (lift g)⁻¹) = 1
  rw [map_mul, map_inv, h g, mul_inv_cancel]

/-- The original character is recovered by multiplying back the lift. -/
theorem removal_recovers (psi lift : G →* U) (g : G) :
    removeCharacter psi lift g * lift g = psi g := by
  change (psi g * (lift g)⁻¹) * lift g = psi g
  group

/-- Two characters with finite image have a finite-image quotient. -/
theorem removal_finite_image (psi lift : G →* U)
    (hp : (Set.range psi).Finite) (hl : (Set.range lift).Finite) :
    (Set.range (removeCharacter psi lift)).Finite := by
  apply ((hp.prod hl).image (fun z : U × U => z.1 * z.2⁻¹)).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨(psi g, lift g), ⟨⟨g,rfl⟩,⟨g,rfl⟩⟩, rfl⟩

end CharacterRemoval

section PrincipalUnits

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Linearization of multiplication of principal units modulo the product
of the two increments. -/
theorem principal_unit_product (x y : R) :
    (1+x)*(1+y)-1 = x+y+x*y := by ring

/-- The first-order principal-unit calculation in a quotient ring. -/
theorem principal_unit_linearization (f : R →+* S) (x y : R)
    (h : f (x*y) = 0) : f ((1+x)*(1+y)-1) = f x+f y := by
  rw [principal_unit_product, map_add, map_add, h, add_zero]

/-- The kernel of the reduction map on units consists of elements of the
form 1+x with x reducing to zero, expressed in the underlying ring. -/
theorem principal_unit_iff (f : R →+* S) (u : R) :
    f u = 1 ↔ ∃ x : R, f x = 0 ∧ u = 1+x := by
  constructor
  · intro hu
    refine ⟨u-1, ?_, ?_⟩
    · rw [map_sub, hu, map_one, sub_self]
    · ring
  · rintro ⟨x,hx,rfl⟩
    rw [map_add, map_one, hx, add_zero]

/-- Multiplication becomes addition in the actual quotient by I squared,
not merely under an arbitrary map annihilating the cross term. -/
theorem ideal_principal_unit_linearization (I : Ideal R) (x y : R)
    (hx : x ∈ I) (hy : y ∈ I) :
    Ideal.Quotient.mk (I * I) ((1+x)*(1+y)-1) =
      Ideal.Quotient.mk (I * I) x + Ideal.Quotient.mk (I * I) y := by
  apply principal_unit_linearization
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul hx hy)

end PrincipalUnits

section FiniteQuotient

variable {G Q U : Type*} [Group G] [Group Q] [Group U]

/-- A character trivial on a finite-index normal subgroup has finite
image, in the explicit finite-quotient presentation of Module 13. -/
theorem finite_image_from_finite_quotient [Finite Q] (pi : G →* Q)
    (chi : G →* U) (hp : Function.Surjective pi)
    (hk : ∀ g, pi g = 1 → chi g = 1) : (Set.range chi).Finite :=
  Module13.finite_image_of_finite_quotient pi chi hp hk

/-- A finite image remains finite after restriction along a homomorphism. -/
theorem finite_image_restriction {H : Type*} [Group H]
    (i : H →* G) (chi : G →* U) (h : (Set.range chi).Finite) :
    (Set.range (chi.comp i)).Finite := by
  apply h.subset
  rintro _ ⟨x,rfl⟩
  exact ⟨i x,rfl⟩

end FiniteQuotient

section WeightArithmetic

/-- The rank-one conclusion uses the dimension cancellation already
verified in Module 12; the tower dimension identity is an input. -/
theorem period_dimension_one (d r : ℕ) (hd : 0 < d) (h : d*r = d) : r = 1 :=
  Module12.period_rank_one d r hd h

/-- Two covariant Hodge--Tate weights in {0,-1} with sum -1 are 0 and -1. -/
theorem covariant_weight_pair (a b : ℤ)
    (_ha : a = 0 ∨ a = -1) (hb : b = 0 ∨ b = -1) (hs : a+b = -1) :
    (a = 0 ∧ b = -1) ∨ (a = -1 ∧ b = 0) := by omega

/-- The ordinary quotient of weight zero forces the other weight to -1. -/
theorem ordinary_kernel_weight (a b : ℤ) (hb : b = 0) (hs : a+b = -1) :
    a = -1 := by omega

/-- Duality negates the weights; a weight-zero quotient gives weight zero. -/
theorem dual_zero_weight (a : ℤ) (ha : a = 0) : -a = 0 := by omega

/-- A zero-weight twist leaves the weight unchanged. -/
theorem finite_twist_weight_arithmetic (a b : ℤ) (hb : b = 0) : a+b = a := by omega

/-- The labelled Hilbert weight is two when the ordered weights are 0,-1. -/
theorem hilbert_weight_two (a b k : ℤ) (ha : a = 0) (hb : b = -1)
    (hk : a-b = k-1) : k = 2 := by omega

/-- Apply the ordered weight calculation simultaneously to every label. -/
theorem parallel_weight_two {I : Type*} (a b k : I → ℤ)
    (ha : ∀ i, a i = 0 ∨ a i = -1) (hb : ∀ i, b i = 0 ∨ b i = -1)
    (hs : ∀ i, a i+b i = -1) (ho : ∀ i, b i ≤ a i)
    (hk : ∀ i, a i-b i = k i-1) : ∀ i, k i = 2 := by
  intro i
  have hp := covariant_weight_pair (a i) (b i) (ha i) (hb i) (hs i)
  rcases hp with h | h
  · exact hilbert_weight_two _ _ _ h.1 h.2 (hk i)
  · rcases h with ⟨ha', hb'⟩
    have hh := ho i
    omega

end WeightArithmetic

end PaperIIClean.Module14


#print axioms PaperIIClean.Module14.rank_one_section
#print axioms PaperIIClean.Module14.rank_one_surjective
#print axioms PaperIIClean.Module14.rank_one_kernel_component
#print axioms PaperIIClean.Module14.rank_one_decomposition
#print axioms PaperIIClean.Module14.rank_one_coordinate_unique
#print axioms PaperIIClean.Module14.rank_one_intersection_zero
#print axioms PaperIIClean.Module14.ordinary_kernel_stable
#print axioms PaperIIClean.Module14.quotient_character_value
#print axioms PaperIIClean.Module14.field_quotient_section
#print axioms PaperIIClean.Module14.field_quotient_surjective
#print axioms PaperIIClean.Module14.splitting_eigenspace_independent
#print axioms PaperIIClean.Module14.reduced_section
#print axioms PaperIIClean.Module14.reduced_quotient_surjective
#print axioms PaperIIClean.Module14.reduce_quotient_equations
#print axioms PaperIIClean.Module14.residual_quotient_ordering
#print axioms PaperIIClean.Module14.residual_ordering_unique
#print axioms PaperIIClean.Module14.reduced_functional_nonzero
#print axioms PaperIIClean.Module14.integral_residual_ordering
#print axioms PaperIIClean.Module14.removeCharacter
#print axioms PaperIIClean.Module14.removal_reduces_to_one
#print axioms PaperIIClean.Module14.removal_recovers
#print axioms PaperIIClean.Module14.removal_finite_image
#print axioms PaperIIClean.Module14.principal_unit_product
#print axioms PaperIIClean.Module14.principal_unit_linearization
#print axioms PaperIIClean.Module14.principal_unit_iff
#print axioms PaperIIClean.Module14.ideal_principal_unit_linearization
#print axioms PaperIIClean.Module14.finite_image_from_finite_quotient
#print axioms PaperIIClean.Module14.finite_image_restriction
#print axioms PaperIIClean.Module14.period_dimension_one
#print axioms PaperIIClean.Module14.covariant_weight_pair
#print axioms PaperIIClean.Module14.ordinary_kernel_weight
#print axioms PaperIIClean.Module14.dual_zero_weight
#print axioms PaperIIClean.Module14.finite_twist_weight_arithmetic
#print axioms PaperIIClean.Module14.hilbert_weight_two
#print axioms PaperIIClean.Module14.parallel_weight_two

/-! Module 64: reduction of an actual linear quotient of a lattice
modulo an ideal. The lattice's finite generation, freeness and
identification with a Galois-stable integral lattice are separate.
Manuscript lem:lattice-ordinary-ordering. -/
namespace PaperIIClean.Module64
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

/-- Reduction modulo I of a linear map: the two congruence
submodules are the ideal multiples of the entire modules. -/
theorem ideal_multiple_preserved (I : Ideal R) (q : M →ₗ[R] N) :
    I • (⊤ : Submodule R M) ≤ (I • (⊤ : Submodule R N)).comap q := by
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
  exact smul_mono_right I (le_top : (⊤ : Submodule R M).map q ≤ ⊤)

def reducedMap (I : Ideal R) (q : M →ₗ[R] N) :
    (M ⧸ (I • (⊤ : Submodule R M))) →ₗ[R]
      (N ⧸ (I • (⊤ : Submodule R N))) :=
  Submodule.mapQ _ _ q (ideal_multiple_preserved I q)

theorem reducedMap_mk (I : Ideal R) (q : M →ₗ[R] N) (x : M) :
    reducedMap I q (Submodule.Quotient.mk x) = Submodule.Quotient.mk (q x) := rfl

theorem reducedMap_surjective (I : Ideal R) (q : M →ₗ[R] N)
    (hq : Function.Surjective q) : Function.Surjective (reducedMap I q) := by
  intro y
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x,rfl⟩ := hq v
  exact ⟨Submodule.Quotient.mk x,rfl⟩

theorem reducedMap_comp (I : Ideal R) (q : M →ₗ[R] N)
    (f : M →ₗ[R] M) (g : N →ₗ[R] N) (h : ∀ x, q (f x) = g (q x))
    (x : M ⧸ (I • (⊤ : Submodule R M))) :
    reducedMap I q (reducedMap I f x) = reducedMap I g (reducedMap I q x) := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [reducedMap_mk,h]

/-- A section of the integral quotient remains a section after reduction. -/
theorem reducedMap_section (I : Ideal R) (q : M →ₗ[R] N) (s : N →ₗ[R] M)
    (h : ∀ y, q (s y) = y) (y : N ⧸ (I • (⊤ : Submodule R N))) :
    reducedMap I q (reducedMap I s y) = y := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [reducedMap_mk,h]

/-- Exactness of the reduced split sequence, expressed on the actual
quotient modules. -/
theorem reducedMap_exact_of_section (I : Ideal R) (q : M →ₗ[R] N)
    (s : N →ₗ[R] M) (h : ∀ y, q (s y) = y)
    (x : M ⧸ (I • (⊤ : Submodule R M))) :
    reducedMap I q x = 0 ↔
      ∃ u : M, q u = 0 ∧ Submodule.Quotient.mk u = x := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  constructor
  · intro hv
    rw [reducedMap_mk] at hv
    have hm := (Submodule.Quotient.mk_eq_zero _).mp hv
    refine ⟨v-s (q v),by rw [map_sub,h,sub_self],?_⟩
    have hs := ideal_multiple_preserved I s hm
    apply (Submodule.Quotient.eq _).mpr
    change v - s (q v) - v ∈ I • (⊤ : Submodule R M)
    have he : v - s (q v) - v = -(s (q v)) := by abel
    rw [he]
    exact Submodule.neg_mem _ hs
  · rintro ⟨u,hu,he⟩
    rw [← he,reducedMap_mk,hu,Submodule.Quotient.mk_zero]

end PaperIIClean.Module64
#print axioms PaperIIClean.Module64.reducedMap
#print axioms PaperIIClean.Module64.reducedMap_surjective
#print axioms PaperIIClean.Module64.reducedMap_comp
#print axioms PaperIIClean.Module64.reducedMap_section
#print axioms PaperIIClean.Module64.reducedMap_exact_of_section

/-! lem:lattice-ordinary-ordering. The image of a genuine integral
linear map is a finitely generated module when its source is finite.
For a rank-one image with a chosen generator, construct the splitting,
reduce it modulo the ideal, and prove the residual ordering from an
upper-triangular coordinate realization of the composition series.
The DVR freeness and arithmetic lattice construction remain inputs. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

theorem image_finite [Module.Finite R M] (q : M →ₗ[R] N) :
    Module.Finite R q.range :=
  Module.Finite.of_surjective q.rangeRestrict (by
    intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩)

theorem reduced_rank_one_quotient (I : Ideal R) (q : M →ₗ[R] R)
    (hq : Function.Surjective q) :
    ∃ s : R →ₗ[R] M, (∀ a, q (s a) = a) ∧
      Function.Surjective (Module64.reducedMap I q) ∧
      (∀ y, Module64.reducedMap I q (Module64.reducedMap I s y) = y) ∧
      (∀ x : M ⧸ (I • (⊤ : Submodule R M)),
        Module64.reducedMap I q x = 0 ↔
          ∃ u : M, q u = 0 ∧ Submodule.Quotient.mk u = x) := by
  obtain ⟨v,hv⟩ := hq 1
  let s : R →ₗ[R] M :=
    { toFun := fun a => a • v
      map_add' := fun a b => add_smul a b v
      map_smul' := fun a b => by change (a*b) • v = a • (b • v); rw [mul_smul] }
  have hs : ∀ a, q (s a) = a := by
    intro a
    change q (a • v) = a
    rw [map_smul,hv,smul_eq_mul,mul_one]
  exact ⟨s,hs,Module64.reducedMap_surjective I q hq,
    Module64.reducedMap_section I q s hs,
    Module64.reducedMap_exact_of_section I q s hs⟩

theorem residual_ordering_from_integral_quotient {k G : Type*} [Field k]
    (f : R →+* k) (a b x y : R) (u v w psi : G → R)
    (hs : a*x+b*y = 1) (h1 : ∀ g, a*u g = psi g*a)
    (h2 : ∀ g, a*v g+b*w g = psi g*b)
    (hd : (fun g => f (u g)) ≠ (fun g => f (w g))) :
    ((fun g => f (psi g)) = (fun g => f (u g)) ∧
      (fun g => f (psi g)) ≠ (fun g => f (w g))) ∨
    ((fun g => f (psi g)) = (fun g => f (w g)) ∧
      (fun g => f (psi g)) ≠ (fun g => f (u g))) :=
  Module14.residual_ordering_unique _ _ _ hd
    (Module14.integral_residual_ordering f a b x y u v w psi hs h1 h2)

end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.image_finite
#print axioms PaperIIClean.Manuscript.LatticeOrdering.reduced_rank_one_quotient
#print axioms PaperIIClean.Manuscript.LatticeOrdering.residual_ordering_from_integral_quotient


/-! Manuscript #44: construct the actual image lattice in the quotient
field.  A finite nonzero submodule of a fraction field over a PID is a
nonzero principal fractional ideal.  Its rank-one generator is derived
rather than supplied as an additional hypothesis. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
open scoped nonZeroDivisors
noncomputable section
variable {R E M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem image_lattice_principal (q : M →ₗ[R] E) (hq : q ≠ 0) :
    ∃ c : E, c ≠ 0 ∧ q.range = Submodule.span R {c} := by
  have hfg : q.range.FG := Module.Finite.iff_fg.mp (image_finite q)
  let I : FractionalIdeal R⁰ E := ⟨q.range,FractionalIdeal.isFractional_of_fg hfg⟩
  letI : q.range.IsPrincipal := (inferInstance : (I : Submodule R E).IsPrincipal)
  obtain ⟨c,hc⟩ := (show q.range.IsPrincipal from inferInstance).principal
  have hc0 : c ≠ 0 := by
    intro h
    subst c
    have hz : q.range = ⊥ := by simpa using hc
    exact hq (LinearMap.range_eq_bot.mp hz)
  exact ⟨c,hc0,hc⟩

/-- Equivariance makes the actual image a stable submodule, and the
existing exact reduction lemma applies to its rank-one coordinates. -/
theorem image_lattice_stable {G : Type*} [Group G]
    (rho : Representation R G M) (psi : G →* Eˣ)
    (q : M →ₗ[R] E)
    (heq : ∀ g v, q (rho g v) = (psi g : E) * q v) :
    ∀ g : G, ∀ y ∈ q.range, (psi g : E) * y ∈ q.range := by
  intro g y hy
  obtain ⟨v,rfl⟩ := hy
  exact ⟨rho g v,heq g v⟩

end
end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.image_lattice_principal
#print axioms PaperIIClean.Manuscript.LatticeOrdering.image_lattice_stable


/-! The principal image lattice gives an actual surjective integral
coordinate quotient; the prior split-reduction theorem now applies
without presupposing a generator or an integral surjection. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
noncomputable section
variable {R E M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem integral_coordinate_quotient (q : M →ₗ[R] E) (hq : q ≠ 0) :
    ∃ (c : E) (q₀ : M →ₗ[R] R),
      c ≠ 0 ∧ Function.Surjective q₀ ∧
      (∀ x : M, q x = (q₀ x) • c) ∧
      ∀ I : Ideal R, Function.Surjective (Module64.reducedMap I q₀) := by
  obtain ⟨c,hc,hspan⟩ := image_lattice_principal q hq
  have hmem : c ∈ q.range := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_singleton _)
  let e : R →ₗ[R] q.range :=
    { toFun := fun a => ⟨a • c,q.range.smul_mem a hmem⟩
      map_add' := fun a b => Subtype.ext (add_smul a b c)
      map_smul' := fun a b => Subtype.ext (mul_smul a b c) }
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      have hh : a • c = b • c :=
        congrArg (fun y : q.range => (y : E)) h
      rw [Algebra.smul_def,Algebra.smul_def] at hh
      exact IsFractionRing.injective R E (mul_right_cancel₀ hc hh)
    · intro y
      have hy : (y : E) ∈ Submodule.span R {c} := hspan ▸ y.property
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨a,ha⟩ := hy
      exact ⟨a,Subtype.ext ha⟩
  let eqv := LinearEquiv.ofBijective e he
  let q₀ := eqv.symm.toLinearMap.comp q.rangeRestrict
  have hq₀ : Function.Surjective q₀ := by
    apply eqv.symm.surjective.comp
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  refine ⟨c,q₀,hc,hq₀,?_,?_⟩
  · intro x
    have hh := eqv.apply_symm_apply (q.rangeRestrict x)
    exact (congrArg (fun y : q.range => (y : E)) hh).symm
  · intro I
    exact Module64.reducedMap_surjective I q₀ hq₀

end
end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.integral_coordinate_quotient


/-! The residual ordering is proved on the actual reduced module from
its two-step stable filtration, not by assuming an upper triangular
integral lift of that filtration. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]

theorem residual_ordering_from_filtration
    (rho : Representation k G W) (S : Submodule k W)
    (chi1 chi2 psi : G → k) (q : W →ₗ[k] k)
    (hq : Function.Surjective q)
    (heq : ∀ g x, q (rho g x) = psi g * q x)
    (hsub : ∀ g (x : W), x ∈ S → rho g x = chi1 g • x)
    (hquot : ∀ g (x : W), rho g x - chi2 g • x ∈ S)
    (hd : chi1 ≠ chi2) :
    (psi = chi1 ∧ psi ≠ chi2) ∨ (psi = chi2 ∧ psi ≠ chi1) := by
  classical
  by_cases h : ∀ x : W, x ∈ S → q x = 0
  · have he : psi = chi2 := by
      funext g
      obtain ⟨x,hx⟩ := hq 1
      have hh := h (rho g x - chi2 g • x) (hquot g x)
      simp only [map_sub,heq,map_smul,smul_eq_mul,hx,mul_one] at hh
      exact sub_eq_zero.mp hh
    exact Or.inr ⟨he,fun hh => hd (hh.symm.trans he)⟩
  · push_neg at h
    obtain ⟨x,hx,hq0⟩ := h
    have he : psi = chi1 := by
      funext g
      have hh := heq g x
      rw [hsub g x hx,map_smul,smul_eq_mul] at hh
      exact (mul_right_cancel₀ hq0 hh).symm
    exact Or.inl ⟨he,fun hh => hd (he.symm.trans hh)⟩

end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.residual_ordering_from_filtration


/-! Restrict the characteristic-zero surjection to the actual spanning
lattice. Nonzeroness of the restricted quotient follows from spanning,
so the existing principal-image theorem applies. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
noncomputable section
variable {R E V : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V]

theorem spanning_lattice_restriction_nonzero
    (L : Submodule R V) (hspan : Submodule.span E (L : Set V) = ⊤)
    (q : V →ₗ[E] E) (hq : Function.Surjective q) :
    (q.restrictScalars R).comp L.subtype ≠ 0 := by
  intro h
  have hle : Submodule.span E (L : Set V) ≤ q.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    change q x = 0
    have hh := LinearMap.congr_fun h (⟨x,hx⟩ : L)
    exact hh
  obtain ⟨v,hv⟩ := hq 1
  have hm : v ∈ Submodule.span E (L : Set V) := by
    rw [hspan]
    exact Submodule.mem_top
  have hz : q v = 0 := hle hm
  exact one_ne_zero (hv.symm.trans hz)

theorem spanning_lattice_integral_quotient
    (L : Submodule R V) [Module.Finite R L]
    (hspan : Submodule.span E (L : Set V) = ⊤)
    (q : V →ₗ[E] E) (hq : Function.Surjective q) :
    ∃ (c : E) (q₀ : L →ₗ[R] R),
      c ≠ 0 ∧ Function.Surjective q₀ ∧
      (∀ x : L, q (x : V) = (q₀ x) • c) ∧
      ∀ I : Ideal R, Function.Surjective (Module64.reducedMap I q₀) := by
  exact integral_coordinate_quotient ((q.restrictScalars R).comp L.subtype)
    (spanning_lattice_restriction_nonzero L hspan q hq)

end
end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.spanning_lattice_restriction_nonzero
#print axioms PaperIIClean.Manuscript.LatticeOrdering.spanning_lattice_integral_quotient


/-! Equivariant reduction of the actual image lattice, in its principal
coordinates. The integral action is the restriction of the characteristic
zero action; the intertwining identity is proved by cancelling its nonzero
generator. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
noncomputable section
variable {R E V G : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V] [Group G]

theorem spanning_lattice_equivariant_reduction
    (L : Submodule R V) [Module.Finite R L]
    (hspan : Submodule.span E (L : Set V) = ⊤)
    (rho : Representation R G L) (q : V →ₗ[E] E)
    (hq : Function.Surjective q) (psi : G →* Rˣ)
    (heq : ∀ g (x : L), q (rho g x : V) = algebraMap R E (psi g : R) * q (x : V)) :
    ∃ (c : E) (q₀ : L →ₗ[R] R),
      c ≠ 0 ∧ Function.Surjective q₀ ∧
      (∀ x : L, q (x : V) = (q₀ x) • c) ∧
      (∀ g x, q₀ (rho g x) = (psi g : R) * q₀ x) ∧
      ∀ I : Ideal R, Function.Surjective (Module64.reducedMap I q₀) ∧
        (∀ g x, Module64.reducedMap I q₀ (Module64.reducedMap I (rho g) x) =
          Module64.reducedMap I ((psi g : R) • (LinearMap.id : R →ₗ[R] R))
            (Module64.reducedMap I q₀ x)) := by
  obtain ⟨c,q₀,hc,hq₀,hcoords,hred⟩ :=
    spanning_lattice_integral_quotient L hspan q hq
  have hcomm : ∀ g x, q₀ (rho g x) = (psi g : R) * q₀ x := by
    intro g x
    have h := heq g x
    rw [hcoords,hcoords,Algebra.smul_def,Algebra.smul_def,← mul_assoc,← map_mul] at h
    exact IsFractionRing.injective R E (mul_right_cancel₀ hc h)
  refine ⟨c,q₀,hc,hq₀,hcoords,hcomm,?_⟩
  intro I
  refine ⟨hred I,?_⟩
  intro g x
  apply Module64.reducedMap_comp
  intro y
  simpa using hcomm g y

end
end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.spanning_lattice_equivariant_reduction


/-! Identify the reduction of the free rank-one target with the actual
residue field.  In particular the residual quotient is obtained from
the integral map, not chosen independently. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
noncomputable section
variable {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Group G]

theorem ideal_multiple_ring_top (I : Ideal R) :
    I • (⊤ : Submodule R R) = (I : Submodule R R) := by
  apply le_antisymm
  · apply Submodule.smul_le.mpr
    intro r hr a ha
    change r*a ∈ I
    rw [mul_comm]
    exact I.mul_mem_left a hr
  · intro r hr
    have h := Submodule.smul_mem_smul hr
      (show (1 : R) ∈ (⊤ : Submodule R R) from Submodule.mem_top)
    simpa only [smul_eq_mul,mul_one] using h

def residueCoordinate (I : Ideal R) (q : M →ₗ[R] R) :
    (M ⧸ (I • (⊤ : Submodule R M))) →ₗ[R] (R ⧸ I) :=
  (I • (⊤ : Submodule R M)).liftQ (I.mkQ.comp q) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change Submodule.Quotient.mk (q x) = 0
    apply (Submodule.Quotient.mk_eq_zero I).mpr
    have hh := Module64.ideal_multiple_preserved I q hx
    change q x ∈ I • (⊤ : Submodule R R) at hh
    rw [ideal_multiple_ring_top] at hh
    exact hh)

theorem residueCoordinate_mk (I : Ideal R) (q : M →ₗ[R] R) (x : M) :
    residueCoordinate I q (Submodule.Quotient.mk x) = Ideal.Quotient.mk I (q x) := rfl

theorem residueCoordinate_surjective (I : Ideal R) (q : M →ₗ[R] R)
    (hq : Function.Surjective q) : Function.Surjective (residueCoordinate I q) := by
  intro y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x,rfl⟩ := hq a
  exact ⟨Submodule.Quotient.mk x,residueCoordinate_mk I q x⟩

theorem residueCoordinate_equivariant (I : Ideal R) (q : M →ₗ[R] R)
    (rho : Representation R G M) (psi : G →* Rˣ)
    (heq : ∀ g x, q (rho g x) = (psi g : R) * q x)
    (g : G) (x : M ⧸ (I • (⊤ : Submodule R M))) :
    residueCoordinate I q (Module64.reducedMap I (rho g) x) =
      Ideal.Quotient.mk I (psi g : R) * residueCoordinate I q x := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Module64.reducedMap_mk,residueCoordinate_mk,residueCoordinate_mk,heq,map_mul]

end
end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.ideal_multiple_ring_top
#print axioms PaperIIClean.Manuscript.LatticeOrdering.residueCoordinate
#print axioms PaperIIClean.Manuscript.LatticeOrdering.residueCoordinate_surjective
#print axioms PaperIIClean.Manuscript.LatticeOrdering.residueCoordinate_equivariant


/-! The characteristic-zero character takes integral unit values as
a consequence of stability of the spanning lattice.  No integral
unit-valued quotient character is assumed in this construction. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
noncomputable section
variable {R E V G : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V] [Group G]

theorem lattice_quotient_character_integral
    (L : Submodule R V) [Module.Finite R L]
    (hspan : Submodule.span E (L : Set V) = ⊤)
    (rho : Representation R G L) (q : V →ₗ[E] E)
    (hq : Function.Surjective q) (psi : G →* Eˣ)
    (heq : ∀ g (x : L), q (rho g x : V) = (psi g : E) * q (x : V)) :
    ∃ psiR : G →* Rˣ, ∀ g, algebraMap R E (psiR g : R) = (psi g : E) := by
  classical
  obtain ⟨c,q₀,hc,hq₀,hcoords,_⟩ := spanning_lattice_integral_quotient L hspan q hq
  obtain ⟨x,hx⟩ := hq₀ 1
  have hvalues : ∀ g : G, ∃ a : R, algebraMap R E a = (psi g : E) := by
    intro g
    refine ⟨q₀ (rho g x),?_⟩
    have h := heq g x
    rw [hcoords,hcoords,hx,one_smul,Algebra.smul_def] at h
    exact mul_right_cancel₀ hc h
  choose a ha using hvalues
  have hinv : ∀ g, a g * a g⁻¹ = 1 := by
    intro g
    apply IsFractionRing.injective R E
    rw [map_mul,ha,ha,map_one,map_inv]
    exact Units.mul_inv (psi g)
  let u : G → Rˣ := fun g => Units.mkOfMulEqOne (a g) (a g⁻¹) (hinv g)
  have hu : ∀ g, algebraMap R E (u g : R) = (psi g : E) := ha
  let psiR : G →* Rˣ :=
    { toFun := u
      map_one' := by
        apply Units.ext
        apply IsFractionRing.injective R E
        change algebraMap R E (u 1 : R) = algebraMap R E (1 : R)
        simpa only [hu, map_one, Units.val_one]
      map_mul' := by
        intro g h
        apply Units.ext
        apply IsFractionRing.injective R E
        change algebraMap R E (u (g*h) : R) =
          algebraMap R E ((u g : R)*(u h : R))
        rw [map_mul,hu,hu,hu,map_mul]
        rfl }
  exact ⟨psiR,hu⟩

end
end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.lattice_quotient_character_integral


/-! Residual ordering directly on the actual quotient module.
A composition series with the two given characters can be expressed
over R by lifting residue-field scalars; the resulting order is
independent of these lifts. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
open IsLocalRing
noncomputable section
variable {R M G : Type*} [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Group G]
local notation "I" => maximalIdeal R
local notation "W" => (M ⧸ (I • (⊤ : Submodule R M)))
local notation "k" => (R ⧸ I)

theorem residueCoordinate_ordering
    (q : M →ₗ[R] R) (hq : Function.Surjective q)
    (rho : Representation R G M) (psi : G →* Rˣ)
    (heq : ∀ g x, q (rho g x) = (psi g : R) * q x)
    (S : Submodule R W) (a b : G → R)
    (hsub : ∀ g (x : W), x ∈ S → Module64.reducedMap I (rho g) x = a g • x)
    (hquot : ∀ g (x : W), Module64.reducedMap I (rho g) x - b g • x ∈ S)
    (hd : (fun g => Ideal.Quotient.mk I (a g)) ≠ (fun g => Ideal.Quotient.mk I (b g))) :
    let c : G → k := fun g => Ideal.Quotient.mk I (psi g : R)
    let c₁ : G → k := fun g => Ideal.Quotient.mk I (a g)
    let c₂ : G → k := fun g => Ideal.Quotient.mk I (b g)
    (c = c₁ ∧ c ≠ c₂) ∨ (c = c₂ ∧ c ≠ c₁) := by
  let qbar := residueCoordinate I q
  have hsurj : Function.Surjective qbar := residueCoordinate_surjective I q hq
  have hact : ∀ g (x : W), qbar (Module64.reducedMap I (rho g) x) =
      Ideal.Quotient.mk I (psi g : R) * qbar x :=
    residueCoordinate_equivariant I q rho psi heq
  have hscalar : ∀ (r : R) (x : W), qbar (r • x) =
      Ideal.Quotient.mk I r * qbar x := by
    intro r x
    rw [map_smul]
    rfl
  by_cases h : ∀ x : W, x ∈ S → qbar x = 0
  · have he : (fun g => Ideal.Quotient.mk I (psi g : R)) =
        (fun g => Ideal.Quotient.mk I (b g)) := by
      funext g
      obtain ⟨x,hx⟩ := hsurj 1
      have hh := h _ (hquot g x)
      rw [map_sub,hact,hscalar,hx,mul_one,mul_one] at hh
      exact sub_eq_zero.mp hh
    exact Or.inr ⟨he,fun hh => hd (hh.symm.trans he)⟩
  · push_neg at h
    obtain ⟨x,hx,hne⟩ := h
    have he : (fun g => Ideal.Quotient.mk I (psi g : R)) =
        (fun g => Ideal.Quotient.mk I (a g)) := by
      funext g
      have hh := hact g x
      rw [hsub g x hx,hscalar] at hh
      exact (mul_right_cancel₀ hne hh).symm
    exact Or.inl ⟨he,fun hh => hd (he.symm.trans hh)⟩

end
end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.residueCoordinate_ordering


/-! Full lattice assembly for lem:lattice-ordinary-ordering. The
composition series is written on the actual reduction of L; a,b are
lifts of its two distinct residual characters. No integral character,
principal generator or reduced quotient is supplied as a hypothesis. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
open IsLocalRing
noncomputable section
variable {R E V G : Type*} [CommRing R] [IsLocalRing R]
  [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V] [Group G]
local notation "I" => maximalIdeal R

theorem manuscript_lattice_ordering
    (L : Submodule R V) [Module.Finite R L]
    (hspan : Submodule.span E (L : Set V) = ⊤)
    (rho : Representation R G L) (q : V →ₗ[E] E)
    (hq : Function.Surjective q) (psi : G →* Eˣ)
    (heq : ∀ g (x : L), q (rho g x : V) = (psi g : E) * q (x : V))
    (S : Submodule R (L ⧸ (I • (⊤ : Submodule R L)))) (a b : G → R)
    (hsub : ∀ g (x : L ⧸ (I • (⊤ : Submodule R L))), x ∈ S →
      Module64.reducedMap I (rho g) x = a g • x)
    (hquot : ∀ g (x : L ⧸ (I • (⊤ : Submodule R L))),
      Module64.reducedMap I (rho g) x - b g • x ∈ S)
    (hd : (fun g => Ideal.Quotient.mk I (a g)) ≠ (fun g => Ideal.Quotient.mk I (b g))) :
    ∃ (psiR : G →* Rˣ) (c : E) (q₀ : L →ₗ[R] R),
      (∀ g, algebraMap R E (psiR g : R) = (psi g : E)) ∧
      c ≠ 0 ∧ Function.Surjective q₀ ∧
      (∀ x : L, q (x : V) = (q₀ x) • c) ∧
      (∀ g x, q₀ (rho g x) = (psiR g : R) * q₀ x) ∧
      Function.Surjective (residueCoordinate I q₀) ∧
      (∀ g x, residueCoordinate I q₀ (Module64.reducedMap I (rho g) x) =
        Ideal.Quotient.mk I (psiR g : R) * residueCoordinate I q₀ x) ∧
      (let chi := fun g => Ideal.Quotient.mk I (psiR g : R)
       let chi₁ := fun g => Ideal.Quotient.mk I (a g)
       let chi₂ := fun g => Ideal.Quotient.mk I (b g)
       (chi = chi₁ ∧ chi ≠ chi₂) ∨ (chi = chi₂ ∧ chi ≠ chi₁)) := by
  obtain ⟨psiR,hpsiR⟩ := lattice_quotient_character_integral L hspan rho q hq psi heq
  have heqR : ∀ g (x : L),
      q (rho g x : V) = algebraMap R E (psiR g : R) * q (x : V) := by
    intro g x
    rw [hpsiR]
    exact heq g x
  obtain ⟨c,q₀,hc,hq₀,hcoords,hcomm,_⟩ :=
    spanning_lattice_equivariant_reduction L hspan rho q hq psiR heqR
  exact ⟨psiR,c,q₀,hpsiR,hc,hq₀,hcoords,hcomm,
    residueCoordinate_surjective I q₀ hq₀,
    residueCoordinate_equivariant I q₀ rho psiR hcomm,
    residueCoordinate_ordering q₀ hq₀ rho psiR hcomm S a b hsub hquot hd⟩

end
end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.manuscript_lattice_ordering


/-! Residue scalars act canonically on the actual lattice reduction.
The following construction removes the need to supply arbitrary
lifts of the residual characters as extra manuscript hypotheses. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
open IsLocalRing
noncomputable section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def residueScalarAction (I : Ideal R) (a : R ⧸ I)
    (x : M ⧸ (I • (⊤ : Submodule R M))) :
    M ⧸ (I • (⊤ : Submodule R M)) :=
  Classical.choose (Ideal.Quotient.mk_surjective a) • x

theorem residueScalarAction_mk (I : Ideal R) (a : R)
    (x : M ⧸ (I • (⊤ : Submodule R M))) :
    residueScalarAction I (Ideal.Quotient.mk I a) x = a • x := by
  let b := Classical.choose (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I a))
  have hb : Ideal.Quotient.mk I b = Ideal.Quotient.mk I a :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I a))
  have hd : b-a ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,hb,sub_self]
  change b • x = a • x
  apply sub_eq_zero.mp
  rw [← sub_smul]
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk ((b-a) • v) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.smul_mem_smul hd Submodule.mem_top)

variable {G : Type*} [Group G] [IsLocalRing R]
local notation "I" => maximalIdeal R
local notation "W" => (M ⧸ (I • (⊤ : Submodule R M)))
local notation "k" => (R ⧸ I)

theorem residual_filtration_scalar_lifts
    (rho : Representation R G M) (S : Submodule R W)
    (chi₁ chi₂ : G → k)
    (hsub : ∀ g (x : W), x ∈ S →
      Module64.reducedMap I (rho g) x = residueScalarAction I (chi₁ g) x)
    (hquot : ∀ g (x : W),
      Module64.reducedMap I (rho g) x - residueScalarAction I (chi₂ g) x ∈ S)
    (hd : chi₁ ≠ chi₂) :
    ∃ a b : G → R,
      (∀ g, Ideal.Quotient.mk I (a g) = chi₁ g) ∧
      (∀ g, Ideal.Quotient.mk I (b g) = chi₂ g) ∧
      (∀ g (x : W), x ∈ S → Module64.reducedMap I (rho g) x = a g • x) ∧
      (∀ g (x : W), Module64.reducedMap I (rho g) x - b g • x ∈ S) ∧
      (fun g => Ideal.Quotient.mk I (a g)) ≠ (fun g => Ideal.Quotient.mk I (b g)) := by
  classical
  choose a ha using (fun g => Ideal.Quotient.mk_surjective (chi₁ g))
  choose b hb using (fun g => Ideal.Quotient.mk_surjective (chi₂ g))
  refine ⟨a,b,ha,hb,?_,?_,?_⟩
  · intro g x hx
    rw [hsub g x hx,← ha g,residueScalarAction_mk]
  · intro g x
    simpa only [← hb g,residueScalarAction_mk] using hquot g x
  · simpa only [ha,hb] using hd

end
end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.residueScalarAction_mk
#print axioms PaperIIClean.Manuscript.LatticeOrdering.residual_filtration_scalar_lifts

/-! Specialize the coefficient structures to the actual valuation
integer ring of a nonarchimedean normed coefficient field. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
open scoped NormedField Valued
variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
  [IsDiscreteValuationRing 𝒪[E]]

theorem coefficient_dvr_fraction_field : IsFractionRing (Valued.integer E) E :=
  (Valuation.integer.integers (NormedField.valuation (K := E))).isFractionRing

theorem coefficient_dvr_local_principal :
    IsLocalRing (Valued.integer E) ∧ IsPrincipalIdealRing (Valued.integer E) :=
  ⟨inferInstance,inferInstance⟩

end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.coefficient_dvr_fraction_field
#print axioms PaperIIClean.Manuscript.LatticeOrdering.coefficient_dvr_local_principal


/-! The coefficient-DVR version with residue-valued characters.
The two-step residual filtration is the Jordan--Hölder realization
of the given residual semisimplification. All other integral and
residual quotient data are constructed from the characteristic-zero
quotient of the original spanning lattice. -/
namespace PaperIIClean.Manuscript.LatticeOrdering
open IsLocalRing
open scoped NormedField Valued
noncomputable section
variable {E V G : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
  [IsDiscreteValuationRing 𝒪[E]]
  [AddCommGroup V] [Module E V] [Module (Valued.integer E) V]
  [IsScalarTower (Valued.integer E) E V] [Group G]
local notation "Ocoeff" => (Valued.integer E)
local notation "I" => maximalIdeal Ocoeff
local notation "k" => (Ocoeff ⧸ I)

theorem coefficient_dvr_lattice_ordering
    (L : Submodule Ocoeff V) [Module.Finite Ocoeff L]
    (hspan : Submodule.span E (L : Set V) = ⊤)
    (rho : Representation Ocoeff G L) (q : V →ₗ[E] E)
    (hq : Function.Surjective q) (psi : G →* Eˣ)
    (heq : ∀ g (x : L), q (rho g x : V) = (psi g : E) * q (x : V))
    (S : Submodule Ocoeff (L ⧸ (I • (⊤ : Submodule Ocoeff L))))
    (chi₁ chi₂ : G → k)
    (hsub : ∀ g (x : L ⧸ (I • (⊤ : Submodule Ocoeff L))), x ∈ S →
      Module64.reducedMap I (rho g) x = residueScalarAction I (chi₁ g) x)
    (hquot : ∀ g (x : L ⧸ (I • (⊤ : Submodule Ocoeff L))),
      Module64.reducedMap I (rho g) x - residueScalarAction I (chi₂ g) x ∈ S)
    (hd : chi₁ ≠ chi₂) :
    ∃ (psiR : G →* Ocoeffˣ) (c : E) (q₀ : L →ₗ[Ocoeff] Ocoeff),
      (∀ g, algebraMap Ocoeff E (psiR g : Ocoeff) = (psi g : E)) ∧
      c ≠ 0 ∧ Function.Surjective q₀ ∧
      (∀ x : L, q (x : V) = (q₀ x) • c) ∧
      (∀ g x, q₀ (rho g x) = (psiR g : Ocoeff) * q₀ x) ∧
      Function.Surjective (residueCoordinate I q₀) ∧
      (∀ g x, residueCoordinate I q₀ (Module64.reducedMap I (rho g) x) =
        Ideal.Quotient.mk I (psiR g : Ocoeff) * residueCoordinate I q₀ x) ∧
      (let chi := fun g => Ideal.Quotient.mk I (psiR g : Ocoeff)
       (chi = chi₁ ∧ chi ≠ chi₂) ∨ (chi = chi₂ ∧ chi ≠ chi₁)) := by
  letI : IsFractionRing Ocoeff E := coefficient_dvr_fraction_field
  obtain ⟨a,b,ha,hb,hsub',hquot',hd'⟩ :=
    residual_filtration_scalar_lifts rho S chi₁ chi₂ hsub hquot hd
  obtain ⟨psiR,c,q₀,hpsiR,hc,hq₀,hcoords,hcomm,hsurj,hact,horder⟩ :=
    manuscript_lattice_ordering L hspan rho q hq psi heq S a b hsub' hquot' hd'
  refine ⟨psiR,c,q₀,hpsiR,hc,hq₀,hcoords,hcomm,hsurj,hact,?_⟩
  simpa only [ha,hb] using horder

end
end PaperIIClean.Manuscript.LatticeOrdering
#print axioms PaperIIClean.Manuscript.LatticeOrdering.coefficient_dvr_lattice_ordering
