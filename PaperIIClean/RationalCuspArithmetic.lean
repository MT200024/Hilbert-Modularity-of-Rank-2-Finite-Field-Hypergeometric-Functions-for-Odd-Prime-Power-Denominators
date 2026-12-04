import PaperIIClean.CompletedCuspParity
import PaperIIClean.PadicBaseCompletion
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! A combined arithmetic certificate for the rational parameter in the
manuscript's two cusp ranges. The completed scale field is a finite
extension of the ordinary p-adic field, the actual branch polynomial
is monic and separable of degree N+1, and every cluster in its algebraic
closure has at most two odd children. The geometric DDMM criterion and
comparison with the prescribed normalized valuation are separate. -/
namespace PaperIIClean.Module43
open Polynomial NumberField IsDedekindDomain WithZero
noncomputable section

private def perturbation {K : Type*} [Field K] (s : Bool) (x : ℚ) : K :=
  if s then -(4 * (x : K)) else 4 * (x : K)

section Certificate
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (perturbation (K := K) s x)
local notation "L" => (Module32.ScaleField (p^a) s z d)
local notation "q" => (Module32.primeAbove L p)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local instance : CharZero E := by
  constructor
  intro m n h
  apply (Nat.cast_injective (R := K))
  apply (f).injective
  simpa only [map_natCast] using h

/-- The constructed scale completion is finite over the actual Q_p. -/
theorem completed_padic_finite :
    ∃ i : ℚ_[p] →+* E, i.Finite := by
  let P : Nat.Primes := ⟨p, Fact.out⟩
  letI := Module32.primeAbove_liesOver L p
  exact ⟨Module38.padicEmbedding q P, Module38.padicEmbedding_finite q P⟩

/-- The polynomial in the manuscript is monic, of degree N+1, splits
in the constructed field, and has no repeated roots. -/
theorem completed_branch_regular (hz : IsPrimitiveRoot z (p^a))
    (ho : Odd p) (hx : x ≠ 0)
    (hk : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ)) :
    (Module42.completedBranchPolynomial p a s z x).Monic ∧
      (Module42.completedBranchPolynomial p a s z x).natDegree = p^a+1 ∧
      (Module42.completedBranchPolynomial p a s z x).Splits ∧
      (Module42.completedBranchPolynomial p a s z x).Separable := by
  classical
  have hF : Nonempty (Module31.CuspRootFamily w p a s (f z) (f d)) :=
    Module32.completed_cusp_family p a s z x hz ho hx hk
  obtain ⟨F⟩ := hF
  have hz' : IsPrimitiveRoot (f z) (p^a) := hz.map_of_injective (f).injective
  have hpv := Module32.scale_completion_prime_log (p^a) s z d p
  have h2 := (Module35.fixed_root_data w p a s (f z) (f d) F hz' ho hpv).1
  have hN : 0 < p^a := pow_pos (Fact.out : Nat.Prime p).pos _
  have hdeg := Module35.full_branch_degree p a s (f d) hN
  have hsplit := Module35.full_branch_splits_and_nodup w p a s (f z) (f d) F ho.pow h2
  have hsep := (Polynomial.nodup_roots_iff_of_splits hdeg.1.ne_zero hsplit.1).mp hsplit.2
  rw [← Module42.completed_signed_identity p a s z x]
  exact ⟨hdeg.1,hdeg.2,hsplit.1,hsep⟩

/-- Joint certificate in the same constructed finite extension. -/
def RationalDepthCertificate : Prop :=
  (∃ i : ℚ_[p] →+* E, i.Finite) ∧
    (Module42.completedBranchPolynomial p a s z x).Monic ∧
    (Module42.completedBranchPolynomial p a s z x).natDegree = p^a+1 ∧
    (Module42.completedBranchPolynomial p a s z x).Splits ∧
    (Module42.completedBranchPolynomial p a s z x).Separable ∧
    Module42.CompletedClusterBound p a s z x

theorem rational_depth_certificate (hz : IsPrimitiveRoot z (p^a))
    (ho : Odd p) (hx : x ≠ 0)
    (hk : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ)) :
    RationalDepthCertificate p a s z x := by
  obtain ⟨hm,hd,hs,hsep⟩ := completed_branch_regular p a s z x hz ho hx hk
  exact ⟨completed_padic_finite p a s z x,hm,hd,hs,hsep,
    Module42.completed_cusp_cluster_bound p a s z x hz ho hx hk⟩

end Certificate

section Canonical
variable (p a : ℕ) [Fact (Nat.Prime p)]
local instance : NeZero (p^a) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
local instance : NeZero ((p^a : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)⟩
local notation "F" => (CyclotomicField (p^a) ℚ)
set_option backward.isDefEq.respectTransparency false in
local instance : IsCyclotomicExtension {p^a} ℚ F := by
  exact CyclotomicField.isCyclotomicExtension (p^a) ℚ
local instance : NumberField F :=
  IsCyclotomicExtension.numberField {p^a} ℚ F
local notation "zeta" => (IsCyclotomicExtension.zeta (p^a) ℚ F)

/-- Select the actual cyclotomic field and the correct cusp from the
disjunction on the original rational parameter. -/
theorem canonical_rational_cusp (xi : ℚ) (ho : Odd p) (h0 : xi ≠ 0) (h1 : xi ≠ 1)
    (h : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p xi : ℚ)-2*(a : ℚ) ∨
      2*(2/((p : ℚ)-1)) ≤ (padicValRat p (1-xi) : ℚ)-2*(a : ℚ)) :
    ∃ s : Bool, RationalDepthCertificate p a s zeta (if s then 1-xi else xi) := by
  have hz := IsCyclotomicExtension.zeta_spec (p^a) ℚ F
  rcases h with h | h
  · refine ⟨false,?_⟩
    exact rational_depth_certificate p a false zeta xi hz ho h0 h
  · refine ⟨true,?_⟩
    exact rational_depth_certificate p a true zeta (1-xi) hz ho
      (sub_ne_zero.mpr h1.symm) h

/-- Arithmetic component for the manuscript's two deep-cusp alternatives. -/
theorem canonical_deep_cusp (xi : ℚ) (ho : Odd p) (hp : 5 ≤ p)
    (h0 : xi ≠ 0) (h1 : xi ≠ 1)
    (h : 2*(a : ℚ)+1 ≤ (padicValRat p xi : ℚ) ∨
      2*(a : ℚ)+1 ≤ (padicValRat p (1-xi) : ℚ)) :
    ∃ s : Bool, RationalDepthCertificate p a s zeta (if s then 1-xi else xi) := by
  apply canonical_rational_cusp p a xi ho h0 h1
  rcases h with h | h
  · exact Or.inl (Module31.deep_general (p := p) a _ hp h)
  · exact Or.inr (Module31.deep_general (p := p) a _ hp h)

end Canonical

section Ternary
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (a : ℕ)
local instance : NeZero (3^a) := ⟨by positivity⟩
local instance : NeZero ((3^a : ℕ) : ℚ) := ⟨by positivity⟩
local notation "F" => (CyclotomicField (3^a) ℚ)
set_option backward.isDefEq.respectTransparency false in
local instance : IsCyclotomicExtension {3^a} ℚ F := by
  exact CyclotomicField.isCyclotomicExtension (3^a) ℚ
local instance : NumberField F :=
  IsCyclotomicExtension.numberField {3^a} ℚ F
local notation "zeta" => (IsCyclotomicExtension.zeta (3^a) ℚ F)

/-- Arithmetic component for the manuscript's ternary alternatives. -/
theorem canonical_ternary_cusp (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1)
    (h : 2*(a : ℚ)+2 ≤ (padicValRat 3 xi : ℚ) ∨
      2*(a : ℚ)+2 ≤ (padicValRat 3 (1-xi) : ℚ)) :
    ∃ s : Bool, RationalDepthCertificate 3 a s zeta (if s then 1-xi else xi) := by
  apply canonical_rational_cusp 3 a xi (by decide) h0 h1
  rcases h with h | h
  · exact Or.inl (Module31.deep_ternary a _ h)
  · exact Or.inr (Module31.deep_ternary a _ h)

end Ternary
end
end PaperIIClean.Module43


/-! Module 48: arithmetic inputs to the application of DDMM,
Theorem 1.9(8), in thm:deep-toric and thm:ternary-toric.
No geometric Jacobian, genus theorem, or Néron-model result is encoded
by a substitute proposition. This is an arithmetic input certificate,
not a formal proof of the imported geometric theorem. -/
namespace PaperIIClean.Module48
open Polynomial NumberField IsDedekindDomain WithZero
noncomputable section

/-- The even degree in the DDMM application is 2g+2, with g >= 2.
This is the numerical genus formula, not a proof about a curve's genus. -/
theorem branch_degree_range (N : ℕ) (ho : Odd N) (hN : 5 ≤ N) :
    N+1 = 2*((N-1)/2)+2 ∧ 2 ≤ (N-1)/2 := by
  obtain ⟨k,hk⟩ := ho
  omega

theorem deep_degree_range (p a : ℕ) (hp : 5 ≤ p) (ha : 1 ≤ a) :
    5 ≤ p^a := by
  cases a with
  | zero => omega
  | succ a =>
    rw [pow_succ]
    have h : 1 ≤ p^a := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega : p ≠ 0))
    calc
      5 ≤ p := hp
      _ = 1*p := by simp
      _ ≤ p^a*p := Nat.mul_le_mul_right p h

theorem ternary_degree_range (a : ℕ) (ha : 2 ≤ a) :
    9 ≤ 3^a := by
  obtain ⟨b,hb⟩ : ∃ b : ℕ, a = 2+b := ⟨a-2,by omega⟩
  rw [hb,pow_add]
  have h : 1 ≤ 3^b := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))
  calc
    9 = 3^2*1 := by decide
    _ ≤ 3^2*3^b := Nat.mul_le_mul_left _ h

section Inputs
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
private def inputPerturbation {K : Type*} [Field K] (s : Bool) (x : ℚ) : K :=
  if s then -(4 * (x : K)) else 4 * (x : K)
local notation "d" => (inputPerturbation (K := K) s x)
local notation "L" => (Module32.ScaleField (p^a) s z d)
local notation "q" => (Module32.primeAbove L p)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local notation "g" => (algebraMap E (AlgebraicClosure E))
local instance : DecidableEq (AlgebraicClosure E) := Classical.decEq _

/-- Two is a unit in the valuation ring, expressed by its actual value.
This supplies the odd-residue-characteristic check in the application. -/
theorem completed_two_unit (ho : Odd p) : (w) (2 : E) = 1 := by
  have hn : ¬ p ∣ 2 := by
    intro h
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h with h | h
    · exact (Fact.out : Nat.Prime p).ne_one h
    · obtain ⟨k,hk⟩ := ho
      omega
  letI := Module32.primeAbove_liesOver L p
  exact Module32.completion_coprime_nat L p q 2 hn

/-- All arithmetic inputs on the same completed field, for any compatible
valuation on its algebraic closure. The degree is given in the exact
even-degree form of the manuscript. Actual hyperelliptic genus and
DDMM's geometric implication remain external proof obligations. -/
theorem ddmm_arithmetic_inputs {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation (AlgebraicClosure E) Γ) (hu : (w).IsEquiv (u.comap g))
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hN : 5 ≤ p^a) (hx : x ≠ 0)
    (hk : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ)) :
    (∃ i : ℚ_[p] →+* E, i.Finite) ∧
      (w) (2 : E) = 1 ∧
      (Module42.completedBranchPolynomial p a s z x).Monic ∧
      (Module42.completedBranchPolynomial p a s z x).natDegree = 2*((p^a-1)/2)+2 ∧
      2 ≤ (p^a-1)/2 ∧
      (Module42.completedBranchPolynomial p a s z x).Separable ∧
      ∃ R : Finset (AlgebraicClosure E),
        (∀ y : AlgebraicClosure E,
          ((Module42.completedBranchPolynomial p a s z x).map g).eval y = 0 ↔ y ∈ R) ∧
        R.card = 2*((p^a-1)/2)+2 ∧
        ∀ P : Finset (AlgebraicClosure E), Module34.IsCluster u R P →
          ((Module41.allChildren u R P).filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  obtain ⟨hm,hd,hs,hsep⟩ := Module43.completed_branch_regular p a s z x hz ho hx hk
  obtain ⟨hdeg,hgen⟩ := branch_degree_range (p^a) ho.pow hN
  obtain ⟨R,hroots,hcard,hbound⟩ :=
    Module42.completed_cusp_cluster_bound_any_extension p a s z x u hu hz ho hx hk
  exact ⟨Module43.completed_padic_finite p a s z x,
    completed_two_unit p a s z x ho,hm,hd.trans hdeg,hgen,hsep,
    R,hroots,hcard.trans hdeg,hbound⟩

end Inputs
end
end PaperIIClean.Module48

#print axioms PaperIIClean.Module48.branch_degree_range
#print axioms PaperIIClean.Module48.deep_degree_range
#print axioms PaperIIClean.Module48.ternary_degree_range
#print axioms PaperIIClean.Module48.completed_two_unit
#print axioms PaperIIClean.Module48.ddmm_arithmetic_inputs


/-! Actual polynomial-chart calculations for the hyperelliptic equation.
The Jacobian partial derivatives here are those of the plane equation,
not a construction of the Jacobian abelian variety. The gluing of
schemes, properness, genus and DDMM reduction remain separate. -/
namespace PaperIIClean.Module48
open Polynomial
noncomputable section

section Charts
variable {R S : Type*} [Field R] [Field S]
variable (i : R →+* S) (P : R[X])

/-- At every geometric point of the finite chart, the two partial
derivatives of Y^2-P(X) cannot vanish together. -/
theorem finite_chart_partial_nonzero (hsep : P.Separable)
    (h2 : (2 : S) ≠ 0) (x y : S) (hxy : y^2 = P.eval₂ i x) :
    2*y ≠ 0 ∨ P.derivative.eval₂ i x ≠ 0 := by
  by_cases hy : y = 0
  · right
    apply hsep.eval₂_derivative_ne_zero i
    rw [← hxy,hy,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · exact Or.inl (mul_ne_zero h2 hy)

/-- The inverse coordinate chart uses the reversed polynomial. Its
constant coefficient is one for the monic branch polynomial. -/
theorem infinity_chart_value (hm : P.Monic) :
    P.reverse.eval₂ i (0 : S) = 1 := by
  rw [eval₂_at_zero, coeff_zero_reverse, hm.leadingCoeff, map_one]

/-- The points above infinity are precisely (0,1) and (0,-1). -/
theorem infinity_points (hm : P.Monic) (y : S) :
    y^2 = P.reverse.eval₂ i (0 : S) ↔ y = 1 ∨ y = -1 := by
  rw [infinity_chart_value i P hm]
  constructor
  · intro h
    have hprod : (y-1)*(y+1) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl) <;> norm_num

/-- At the points over infinity the partial derivative in the second
coordinate is nonzero in characteristic different from two. -/
theorem infinity_partial_nonzero (hm : P.Monic) (h2 : (2 : S) ≠ 0)
    (y : S) (hy : y^2 = P.reverse.eval₂ i (0 : S)) : 2*y ≠ 0 := by
  rcases (infinity_points i P hm y).mp hy with h | h
  · simpa [h] using h2
  · rw [h]
    exact mul_ne_zero h2 (neg_ne_zero.mpr one_ne_zero)

/-- On the overlap of the two charts the genuine coordinate substitution
is X'=1/X, Y'=Y/X^(g+1) for degree 2g+2. -/
theorem infinity_chart_transition (g : ℕ) (hd : P.natDegree = 2*(g+1))
    (x y : S) (hx : x ≠ 0) (hy : y^2 = P.eval₂ i x) :
    (y/x^(g+1))^2 = P.reverse.eval₂ i x⁻¹ := by
  letI : Invertible x := invertibleOfNonzero hx
  have h := Polynomial.eval₂_reverse_mul_pow i x P
  rw [invOf_eq_inv, hd] at h
  rw [div_pow, ← pow_mul]
  rw [show (g+1)*2 = 2*(g+1) by omega, hy, ← h]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx)

end Charts
end
end PaperIIClean.Module48

#print axioms PaperIIClean.Module48.finite_chart_partial_nonzero
#print axioms PaperIIClean.Module48.infinity_chart_value
#print axioms PaperIIClean.Module48.infinity_points
#print axioms PaperIIClean.Module48.infinity_partial_nonzero
#print axioms PaperIIClean.Module48.infinity_chart_transition


/-! Actual affine coordinate algebras of the double cover of the line.
The two algebras are quotients by the quadratic equation, not abstract
surrogates for a curve. Scheme gluing and properness are still open. -/
namespace PaperIIClean.Module48
open Polynomial
noncomputable section
section CoordinateAlgebra
variable {K : Type*} [Field K]

/-- W^2 - f(Z), regarded as a polynomial in W over K[Z]. -/
def chartEquation (P : K[X]) : Polynomial K[X] := X^2 - C P

theorem chartEquation_monic (P : K[X]) : (chartEquation P).Monic :=
  monic_X_pow_sub_C P (by decide : (2 : ℕ) ≠ 0)

theorem chartEquation_degree (P : K[X]) : (chartEquation P).natDegree = 2 := by
  unfold chartEquation
  exact natDegree_X_pow_sub_C

/-- The actual affine coordinate ring K[Z,W]/(W^2-f(Z)).
For the chart above infinity take P.reverse. -/
abbrev ChartRing (P : K[X]) := AdjoinRoot (chartEquation P)

def chartZ (P : K[X]) : ChartRing P := AdjoinRoot.of (chartEquation P) X

def chartW (P : K[X]) : ChartRing P := AdjoinRoot.root (chartEquation P)

/-- The universal coordinates satisfy the defining relation. -/
theorem chart_relation (P : K[X]) :
    (chartW P)^2 = AdjoinRoot.of (chartEquation P) P := by
  have h := AdjoinRoot.eval₂_root (chartEquation P)
  change (X^2 - C P : Polynomial K[X]).eval₂
    (AdjoinRoot.of (chartEquation P)) (chartW P) = 0 at h
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

/-- The double cover of each affine line is finite free of rank two:
the basis is indexed by Fin 2 and consists of powers of W. -/
def chartPowerBasis (P : K[X]) : PowerBasis K[X] (ChartRing P) :=
  AdjoinRoot.powerBasis' (chartEquation_monic P)

theorem chartPowerBasis_dim (P : K[X]) : (chartPowerBasis P).dim = 2 :=
  chartEquation_degree P

theorem chartPowerBasis_gen (P : K[X]) : (chartPowerBasis P).gen = chartW P := rfl

/-- The polynomial algebra of the base line embeds in the chart ring. -/
theorem chart_base_injective (P : K[X]) :
    Function.Injective (AdjoinRoot.of (chartEquation P)) := by
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos (chartEquation_monic P)
  rw [degree_eq_natDegree (chartEquation_monic P).ne_zero, chartEquation_degree]
  decide

variable {S : Type*} [Field S] (i : K →+* S) (P : K[X]) (x y : S)

/-- Every point satisfying the affine equation gives an actual evaluation
homomorphism on its coordinate ring. -/
def chartPoint (h : y^2 = P.eval₂ i x) : ChartRing P →+* S :=
  AdjoinRoot.lift (eval₂RingHom i x) y (by
    simpa only [chartEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
      coe_eval₂RingHom,sub_eq_zero] using h)

theorem chartPoint_Z (h : y^2 = P.eval₂ i x) :
    chartPoint i P x y h (chartZ P) = x := by
  simp [chartPoint,chartZ]

theorem chartPoint_W (h : y^2 = P.eval₂ i x) :
    chartPoint i P x y h (chartW P) = y := by
  simp [chartPoint,chartW]

end CoordinateAlgebra
end
end PaperIIClean.Module48

#print axioms PaperIIClean.Module48.chart_relation
#print axioms PaperIIClean.Module48.chartPowerBasis_dim
#print axioms PaperIIClean.Module48.chart_base_injective
#print axioms PaperIIClean.Module48.chartPoint_Z
#print axioms PaperIIClean.Module48.chartPoint_W


/-! Module 49: the actual localized coordinate algebra on the overlap
of the hyperelliptic charts. The forward transition is constructed
as a ring homomorphism, not just a field-valued point identity.
Its inverse and scheme gluing are subsequent obligations. -/
namespace PaperIIClean.Module49
open Polynomial
noncomputable section

section InvertibleChart
variable {K S : Type*} [Field K] [CommRing S]
variable (i : K →+* S) (P : K[X])

/-- The overlap relation holds over arbitrary commutative rings,
including the localization of the affine coordinate ring. -/
theorem overlap_relation_of_invertible (g : ℕ)
    (hd : P.natDegree = 2*(g+1)) (x y : S) [Invertible x]
    (hy : y^2 = P.eval₂ i x) :
    (y*(⅟x)^(g+1))^2 = P.reverse.eval₂ i (⅟x) := by
  have h := Polynomial.eval₂_reverse_mul_pow i x P
  rw [hd] at h
  calc
    (y*(⅟x)^(g+1))^2 = y^2*(⅟x)^(2*(g+1)) := by
      rw [mul_pow, ← pow_mul, show (g+1)*2 = 2*(g+1) by omega]
    _ = P.reverse.eval₂ i (⅟x) := by
      rw [hy, ← h, mul_assoc, ← mul_pow, mul_invOf_self, one_pow, mul_one]

end InvertibleChart

section LocalizedChart
variable {K : Type*} [Field K] (P : K[X])

/-- The coordinate ring of the basic open Z ≠ 0 in the finite chart. -/
abbrev ChartOverlap := Localization.Away (Module48.chartZ P)

def overlapZ : ChartOverlap P :=
  algebraMap (Module48.ChartRing P) (ChartOverlap P) (Module48.chartZ P)

def overlapW : ChartOverlap P :=
  algebraMap (Module48.ChartRing P) (ChartOverlap P) (Module48.chartW P)

def overlapInvZ : ChartOverlap P :=
  IsLocalization.Away.invSelf (S := ChartOverlap P) (Module48.chartZ P)

theorem overlapZ_mul_inv : overlapZ P * overlapInvZ P = 1 :=
  IsLocalization.Away.mul_invSelf (S := ChartOverlap P) (Module48.chartZ P)

def overlapConstants : K →+* ChartOverlap P :=
  (algebraMap (Module48.ChartRing P) (ChartOverlap P)).comp
    ((AdjoinRoot.of (Module48.chartEquation P)).comp (C : K →+* K[X]))

/-- The original equation still holds in the actual localization. -/
theorem overlap_relation :
    (overlapW P)^2 = P.eval₂ (overlapConstants P) (overlapZ P) := by
  let m := algebraMap (Module48.ChartRing P) (ChartOverlap P)
  have he : eval₂RingHom (overlapConstants P) (overlapZ P) =
      m.comp (AdjoinRoot.of (Module48.chartEquation P)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [overlapConstants,m]
    · simp [overlapZ,Module48.chartZ,m]
  change (m (Module48.chartW P))^2 = _
  rw [← map_pow, Module48.chart_relation]
  change (m.comp (AdjoinRoot.of (Module48.chartEquation P))) P =
    eval₂RingHom (overlapConstants P) (overlapZ P) P
  rw [he]

/-- Substitution T=1/Z, V=W/Z^(g+1) into the localized finite chart. -/
theorem overlap_reverse_relation (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    (overlapW P * (overlapInvZ P)^(g+1))^2 =
      P.reverse.eval₂ (overlapConstants P) (overlapInvZ P) := by
  letI : Invertible (overlapZ P) :=
    ⟨overlapInvZ P, by rw [mul_comm]; exact overlapZ_mul_inv P,
      overlapZ_mul_inv P⟩
  exact overlap_relation_of_invertible (overlapConstants P) P g hd
    (overlapZ P) (overlapW P) (overlap_relation P)

/-- A genuine map from the infinity coordinate ring to the finite
overlap ring, induced by the quadratic defining equation. -/
def infinityToOverlap (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    Module48.ChartRing P.reverse →+* ChartOverlap P :=
  AdjoinRoot.lift (eval₂RingHom (overlapConstants P) (overlapInvZ P))
    (overlapW P * (overlapInvZ P)^(g+1)) (by
      simpa only [Module48.chartEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
        coe_eval₂RingHom,sub_eq_zero] using overlap_reverse_relation P g hd)

/-- Evaluate the first coordinate before specializing the target to a
localization. Keeping the codomain abstract avoids unfolding dependent
localization instances during rewriting. -/
private theorem lift_chart_X {S : Type*} [CommRing S]
    (Q : Polynomial K[X]) (i : K →+* S) (x y : S)
    (h : Q.eval₂ (eval₂RingHom i x) y = 0) :
    AdjoinRoot.lift (eval₂RingHom i x) y h (AdjoinRoot.of Q X) = x := by
  simpa only [coe_eval₂RingHom, eval₂_X] using
    (AdjoinRoot.lift_of (x := (X : K[X])) h)

theorem infinityToOverlap_Z (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    infinityToOverlap P g hd (Module48.chartZ P.reverse) = overlapInvZ P := by
  exact lift_chart_X (Module48.chartEquation P.reverse)
    (overlapConstants P) (overlapInvZ P) (overlapW P * (overlapInvZ P)^(g+1))
    (by
      simpa only [Module48.chartEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
        coe_eval₂RingHom,sub_eq_zero] using overlap_reverse_relation P g hd)

theorem infinityToOverlap_W (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    infinityToOverlap P g hd (Module48.chartW P.reverse) =
      overlapW P * (overlapInvZ P)^(g+1) := by
  simp [infinityToOverlap,Module48.chartW]

/-- The transition inverts the infinity coordinate, so the map extends
to the actual intersection of the two basic opens. -/
def infinityOverlapToFinite (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    ChartOverlap P.reverse →+* ChartOverlap P :=
  Localization.awayLift (infinityToOverlap P g hd) (Module48.chartZ P.reverse)
    (by
      rw [infinityToOverlap_Z]
      exact isUnit_iff_exists_inv.mpr ⟨overlapZ P, by
        rw [mul_comm]; exact overlapZ_mul_inv P⟩)

end LocalizedChart
end
end PaperIIClean.Module49

#print axioms PaperIIClean.Module49.overlap_relation_of_invertible
#print axioms PaperIIClean.Module49.overlapZ_mul_inv
#print axioms PaperIIClean.Module49.overlap_relation
#print axioms PaperIIClean.Module49.overlap_reverse_relation
#print axioms PaperIIClean.Module49.infinityToOverlap_Z
#print axioms PaperIIClean.Module49.infinityToOverlap_W
#print axioms PaperIIClean.Module49.infinityOverlapToFinite


/-! Reverse chart transition, with the degree of the original
polynomial used throughout. We do not assume that reversing a
polynomial preserves its degree. -/
namespace PaperIIClean.Module49
open Polynomial
noncomputable section

section Inverse
variable {K S : Type*} [Field K] [CommRing S]
variable (i : K →+* S) (P : K[X])

/-- The reverse substitution holds for every invertible coordinate,
even when the reversed polynomial has smaller degree. -/
theorem inverse_overlap_relation_of_invertible (g : ℕ)
    (hd : P.natDegree = 2*(g+1)) (t v : S) [Invertible t]
    (hv : v^2 = P.reverse.eval₂ i t) :
    (v*(⅟t)^(g+1))^2 = P.eval₂ i (⅟t) := by
  letI : Invertible (⅟t) := ⟨t, mul_invOf_self t, invOf_mul_self t⟩
  have h := Polynomial.eval₂_reverse_mul_pow i (⅟t) P
  change P.reverse.eval₂ i t * (⅟t)^P.natDegree = P.eval₂ i (⅟t) at h
  rw [hd] at h
  rw [mul_pow, ← pow_mul, show (g+1)*2 = 2*(g+1) by omega, hv]
  exact h

end Inverse

section InverseLocalized
variable {K : Type*} [Field K] (P : K[X])

theorem inverse_overlap_relation (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    (overlapW P.reverse * (overlapInvZ P.reverse)^(g+1))^2 =
      P.eval₂ (overlapConstants P.reverse) (overlapInvZ P.reverse) := by
  letI : Invertible (overlapZ P.reverse) :=
    ⟨overlapInvZ P.reverse, by rw [mul_comm]; exact overlapZ_mul_inv P.reverse,
      overlapZ_mul_inv P.reverse⟩
  exact inverse_overlap_relation_of_invertible (overlapConstants P.reverse) P g hd
    (overlapZ P.reverse) (overlapW P.reverse) (overlap_relation P.reverse)

/-- The reverse map on the actual affine coordinate rings. -/
def finiteToInfinityOverlap (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    Module48.ChartRing P →+* ChartOverlap P.reverse :=
  AdjoinRoot.lift (eval₂RingHom (overlapConstants P.reverse) (overlapInvZ P.reverse))
    (overlapW P.reverse * (overlapInvZ P.reverse)^(g+1)) (by
      simpa only [Module48.chartEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
        coe_eval₂RingHom,sub_eq_zero] using inverse_overlap_relation P g hd)

theorem finiteToInfinityOverlap_Z (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    finiteToInfinityOverlap P g hd (Module48.chartZ P) = overlapInvZ P.reverse := by
  exact lift_chart_X (Module48.chartEquation P)
    (overlapConstants P.reverse) (overlapInvZ P.reverse)
    (overlapW P.reverse * (overlapInvZ P.reverse)^(g+1))
    (by
      simpa only [Module48.chartEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
        coe_eval₂RingHom,sub_eq_zero] using inverse_overlap_relation P g hd)

theorem finiteToInfinityOverlap_W (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    finiteToInfinityOverlap P g hd (Module48.chartW P) =
      overlapW P.reverse * (overlapInvZ P.reverse)^(g+1) := by
  simp [finiteToInfinityOverlap,Module48.chartW]

/-- The reverse homomorphism on the localized coordinate algebras. -/
def finiteOverlapToInfinity (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    ChartOverlap P →+* ChartOverlap P.reverse :=
  Localization.awayLift (finiteToInfinityOverlap P g hd) (Module48.chartZ P)
    (by
      rw [finiteToInfinityOverlap_Z]
      exact isUnit_iff_exists_inv.mpr ⟨overlapZ P.reverse, by
        rw [mul_comm]; exact overlapZ_mul_inv P.reverse⟩)

/-- Applying the coordinate substitutions twice recovers the
original second coordinate over any commutative ring. -/
theorem overlap_second_coordinate_twice {S : Type*} [CommRing S]
    (x xinv y : S) (h : x*xinv = 1) (g : ℕ) :
    (y*xinv^(g+1))*x^(g+1) = y := by
  calc
    _ = y*(x*xinv)^(g+1) := by rw [mul_pow]; ring
    _ = y := by rw [h,one_pow,mul_one]

end InverseLocalized
end
end PaperIIClean.Module49

#print axioms PaperIIClean.Module49.inverse_overlap_relation_of_invertible
#print axioms PaperIIClean.Module49.inverse_overlap_relation
#print axioms PaperIIClean.Module49.finiteToInfinityOverlap_Z
#print axioms PaperIIClean.Module49.finiteToInfinityOverlap_W
#print axioms PaperIIClean.Module49.finiteOverlapToInfinity
#print axioms PaperIIClean.Module49.overlap_second_coordinate_twice


/-! The two genuine localized ring homomorphisms are inverse.
This constructs their ring equivalence, not yet the glued scheme. -/
namespace PaperIIClean.Module49
open Polynomial
noncomputable section
variable {K : Type*} [Field K] (P : K[X])

/-- The localized coordinate ring is generated, in the sense of
ring-homomorphism extensionality, by constants and the two coordinates. -/
theorem overlap_hom_ext {S : Type*} [CommRing S]
    {a b : ChartOverlap P →+* S}
    (hc : ∀ k : K, a (overlapConstants P k) = b (overlapConstants P k))
    (hz : a (overlapZ P) = b (overlapZ P))
    (hw : a (overlapW P) = b (overlapW P)) : a = b := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Module48.chartZ P))
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro k
      exact hc k
    · exact hz
  · exact hw

theorem forward_overlap_Z (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    infinityOverlapToFinite P g hd (overlapZ P.reverse) = overlapInvZ P := by
  unfold infinityOverlapToFinite overlapZ
  rw [IsLocalization.Away.lift_eq, infinityToOverlap_Z]

theorem forward_overlap_W (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    infinityOverlapToFinite P g hd (overlapW P.reverse) =
      overlapW P * (overlapInvZ P)^(g+1) := by
  unfold infinityOverlapToFinite overlapW
  rw [IsLocalization.Away.lift_eq, infinityToOverlap_W]
  rfl

theorem reverse_overlap_Z (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    finiteOverlapToInfinity P g hd (overlapZ P) = overlapInvZ P.reverse := by
  unfold finiteOverlapToInfinity overlapZ
  rw [IsLocalization.Away.lift_eq, finiteToInfinityOverlap_Z]

theorem reverse_overlap_W (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    finiteOverlapToInfinity P g hd (overlapW P) =
      overlapW P.reverse * (overlapInvZ P.reverse)^(g+1) := by
  unfold finiteOverlapToInfinity overlapW
  rw [IsLocalization.Away.lift_eq, finiteToInfinityOverlap_W]
  rfl

theorem forward_overlap_constants (g : ℕ) (hd : P.natDegree = 2*(g+1)) (k : K) :
    infinityOverlapToFinite P g hd (overlapConstants P.reverse k) =
      overlapConstants P k := by
  change infinityOverlapToFinite P g hd
    (algebraMap (Module48.ChartRing P.reverse) (ChartOverlap P.reverse)
      (AdjoinRoot.of (Module48.chartEquation P.reverse) (C k))) = _
  unfold infinityOverlapToFinite
  rw [IsLocalization.Away.lift_eq]
  unfold infinityToOverlap
  rw [AdjoinRoot.lift_of]
  simp

theorem reverse_overlap_constants (g : ℕ) (hd : P.natDegree = 2*(g+1)) (k : K) :
    finiteOverlapToInfinity P g hd (overlapConstants P k) =
      overlapConstants P.reverse k := by
  change finiteOverlapToInfinity P g hd
    (algebraMap (Module48.ChartRing P) (ChartOverlap P)
      (AdjoinRoot.of (Module48.chartEquation P) (C k))) = _
  unfold finiteOverlapToInfinity
  rw [IsLocalization.Away.lift_eq]
  unfold finiteToInfinityOverlap
  rw [AdjoinRoot.lift_of]
  simp

private theorem map_inverse_eq {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {a a' : A} {b b' : B}
    (ha : a*a' = 1) (hb : b*b' = 1) (h : f a = b) : f a' = b' := by
  have h' : b * f a' = 1 := by
    rw [← h, ← map_mul, ha, map_one]
  calc
    f a' = 1 * f a' := (one_mul _).symm
    _ = (b*b')*f a' := by rw [hb]
    _ = b'*(b*f a') := by ring
    _ = b' := by rw [h',mul_one]

theorem forward_overlap_inv (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    infinityOverlapToFinite P g hd (overlapInvZ P.reverse) = overlapZ P := by
  apply map_inverse_eq _ (overlapZ_mul_inv P.reverse)
  · rw [mul_comm]
    exact overlapZ_mul_inv P
  · exact forward_overlap_Z P g hd

theorem reverse_overlap_inv (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    finiteOverlapToInfinity P g hd (overlapInvZ P) = overlapZ P.reverse := by
  apply map_inverse_eq _ (overlapZ_mul_inv P)
  · rw [mul_comm]
    exact overlapZ_mul_inv P.reverse
  · exact reverse_overlap_Z P g hd

theorem forward_comp_reverse (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    (infinityOverlapToFinite P g hd).comp (finiteOverlapToInfinity P g hd) =
      RingHom.id (ChartOverlap P) := by
  apply overlap_hom_ext P
  · intro k
    change infinityOverlapToFinite P g hd
      (finiteOverlapToInfinity P g hd (overlapConstants P k)) = overlapConstants P k
    rw [reverse_overlap_constants,forward_overlap_constants]
  · change infinityOverlapToFinite P g hd
      (finiteOverlapToInfinity P g hd (overlapZ P)) = overlapZ P
    rw [reverse_overlap_Z,forward_overlap_inv]
  · change infinityOverlapToFinite P g hd
      (finiteOverlapToInfinity P g hd (overlapW P)) = overlapW P
    rw [reverse_overlap_W,map_mul,map_pow,forward_overlap_W,forward_overlap_inv]
    exact overlap_second_coordinate_twice (overlapZ P) (overlapInvZ P)
      (overlapW P) (overlapZ_mul_inv P) g

theorem reverse_comp_forward (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    (finiteOverlapToInfinity P g hd).comp (infinityOverlapToFinite P g hd) =
      RingHom.id (ChartOverlap P.reverse) := by
  apply overlap_hom_ext P.reverse
  · intro k
    change finiteOverlapToInfinity P g hd
      (infinityOverlapToFinite P g hd (overlapConstants P.reverse k)) = overlapConstants P.reverse k
    rw [forward_overlap_constants,reverse_overlap_constants]
  · change finiteOverlapToInfinity P g hd
      (infinityOverlapToFinite P g hd (overlapZ P.reverse)) = overlapZ P.reverse
    rw [forward_overlap_Z,reverse_overlap_inv]
  · change finiteOverlapToInfinity P g hd
      (infinityOverlapToFinite P g hd (overlapW P.reverse)) = overlapW P.reverse
    rw [forward_overlap_W,map_mul,map_pow,reverse_overlap_W,reverse_overlap_inv]
    exact overlap_second_coordinate_twice (overlapZ P.reverse) (overlapInvZ P.reverse)
      (overlapW P.reverse) (overlapZ_mul_inv P.reverse) g

/-- The actual coordinate-ring isomorphism on the common basic open. -/
def chartOverlapEquiv (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    ChartOverlap P ≃+* ChartOverlap P.reverse :=
  RingEquiv.ofRingHom (finiteOverlapToInfinity P g hd) (infinityOverlapToFinite P g hd)
    (reverse_comp_forward P g hd) (forward_comp_reverse P g hd)

end
end PaperIIClean.Module49

#print axioms PaperIIClean.Module49.overlap_hom_ext
#print axioms PaperIIClean.Module49.forward_comp_reverse
#print axioms PaperIIClean.Module49.reverse_comp_forward
#print axioms PaperIIClean.Module49.chartOverlapEquiv


/-! Module 50: glue the actual affine spectra using the overlap
ring equivalence. Mathlib's locally directed colimit of open
immersions constructs a scheme, with a covering by open charts.
Properness, smoothness, genus and geometric reduction remain open. -/
namespace PaperIIClean.Module50
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] (P : K[X])

/-- The affine scheme of the quadratic chart. -/
def affineChart : Scheme.{u} := Spec (CommRingCat.of (Module48.ChartRing P))

/-- Its principal open with the base coordinate inverted. -/
def overlapScheme : Scheme.{u} := Spec (CommRingCat.of (Module49.ChartOverlap P))

def overlapInclusion : overlapScheme P ⟶ affineChart P :=
  Spec.map (CommRingCat.ofHom (algebraMap (Module48.ChartRing P) (Module49.ChartOverlap P)))

set_option maxHeartbeats 2000000 in
instance overlapInclusion_open : IsOpenImmersion (overlapInclusion P) := by
  exact AlgebraicGeometry.Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of (Module48.ChartRing P)) (Module48.chartZ P)

/-- The common open is identified with the open of the infinity chart
by the actual contravariant spectrum of the ring isomorphism. -/
def overlapTransition (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    overlapScheme P ⟶ overlapScheme P.reverse :=
  Spec.map (CommRingCat.ofHom (Module49.chartOverlapEquiv P g hd).symm.toRingHom)

instance overlapTransition_iso (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    IsIso (overlapTransition P g hd) := by
  let e := (Module49.chartOverlapEquiv P g hd).symm
  letI : IsIso (CommRingCat.ofHom e.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  change IsIso (Spec.map (CommRingCat.ofHom e.toRingHom))
  infer_instance

def infinityInclusion (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    overlapScheme P ⟶ affineChart P.reverse :=
  overlapTransition P g hd ≫ overlapInclusion P.reverse

instance infinityInclusion_open (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    IsOpenImmersion (infinityInclusion P g hd) := by
  letI : IsOpenImmersion (overlapInclusion P.reverse) := overlapInclusion_open P.reverse
  letI : IsIso (overlapTransition P g hd) := overlapTransition_iso P g hd
  letI : IsOpenImmersion (overlapTransition P g hd) := inferInstance
  exact IsOpenImmersion.comp (overlapTransition P g hd) (overlapInclusion P.reverse)

/-- The two charts of the desired double cover of the projective line. -/
def charts : Bool → Scheme.{u}
  | false => affineChart P
  | true => affineChart P.reverse

def overlapMaps (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    ∀ b : Bool, overlapScheme P ⟶ charts P b
  | false => overlapInclusion P
  | true => infinityInclusion P g hd

instance overlapMaps_open (g : ℕ) (hd : P.natDegree = 2*(g+1)) (b : Bool) :
    IsOpenImmersion (overlapMaps P g hd b) := by
  cases b
  · exact overlapInclusion_open P
  · exact infinityInclusion_open P g hd

/-- The span consisting of the actual common open and the two charts. -/
def chartDiagram (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan (overlapScheme P) (charts P) (overlapMaps P g hd)

instance chartDiagram_open (g : ℕ) (hd : P.natDegree = 2*(g+1))
    {i j : WidePushoutShape Bool} (f : i ⟶ j) :
    IsOpenImmersion ((chartDiagram P g hd).map f) := by
  change WidePushoutShape.Hom i j at f
  cases f with
  | id i =>
    change IsOpenImmersion (𝟙 ((chartDiagram P g hd).obj i))
    infer_instance
  | init b =>
    exact overlapMaps_open P g hd b

/-- The actual glued hyperelliptic scheme, not just a predicate on
a formal curve. Existence is supplied by Mathlib's gluing theorem. -/
def hyperellipticScheme (g : ℕ) (hd : P.natDegree = 2*(g+1)) : Scheme.{u} :=
  colimit (chartDiagram P g hd)

def chartImmersion (g : ℕ) (hd : P.natDegree = 2*(g+1)) (b : Bool) :
    charts P b ⟶ hyperellipticScheme P g hd :=
  colimit.ι (chartDiagram P g hd) (some b)

instance chartImmersion_open (g : ℕ) (hd : P.natDegree = 2*(g+1)) (b : Bool) :
    IsOpenImmersion (chartImmersion P g hd b) := by
  let U := Scheme.IsLocallyDirected.openCover (chartDiagram P g hd)
  exact U.map_prop (some b)

theorem chart_gluing_condition (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    overlapInclusion P ≫ chartImmersion P g hd false =
      infinityInclusion P g hd ≫ chartImmersion P g hd true := by
  have h0 := colimit.w (chartDiagram P g hd) (WidePushoutShape.Hom.init false)
  have h1 := colimit.w (chartDiagram P g hd) (WidePushoutShape.Hom.init true)
  exact h0.trans h1.symm

/-- Every point belongs to one of the actual two affine charts. -/
theorem charts_cover (g : ℕ) (hd : P.natDegree = 2*(g+1))
    (x : hyperellipticScheme P g hd) :
    ∃ b : Bool, ∃ y : charts P b, chartImmersion P g hd b y = x := by
  obtain ⟨i,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (chartDiagram P g hd) x
  cases i with
  | none =>
    refine ⟨false,overlapInclusion P y,?_⟩
    have h := colimit.w (chartDiagram P g hd) (WidePushoutShape.Hom.init false)
    change overlapInclusion P ≫ chartImmersion P g hd false =
      colimit.ι (chartDiagram P g hd) none at h
    have he := congrArg (fun k : overlapScheme P ⟶ hyperellipticScheme P g hd => k y) h
    exact he.trans hy
  | some b =>
    exact ⟨b,y,hy⟩

end
end PaperIIClean.Module50

#print axioms PaperIIClean.Module50.hyperellipticScheme
#print axioms PaperIIClean.Module50.overlapTransition_iso
#print axioms PaperIIClean.Module50.chartImmersion_open
#print axioms PaperIIClean.Module50.chart_gluing_condition
#print axioms PaperIIClean.Module50.charts_cover


/-! Module 51: finite free quadratic chart morphisms, and the
compatibility of their base principal opens. These local results
do not yet assert global finiteness or properness of the curve. -/
namespace PaperIIClean.Module51
open Polynomial CategoryTheory AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] (P : K[X])

/-- A basis of the genuine quadratic algebra indexed by Fin 2. -/
def quadraticBasis : Module.Basis (Fin 2) K[X] (Module48.ChartRing P) :=
  (Module48.chartPowerBasis P).basis.reindex
    (finCongr (Module48.chartPowerBasis_dim P))

theorem chart_finite : Module.Finite K[X] (Module48.ChartRing P) :=
  (Module48.chartPowerBasis P).finite

theorem chart_free : Module.Free K[X] (Module48.ChartRing P) :=
  Module.Free.of_basis (quadraticBasis P)

theorem chart_finite_ringHom :
    (AdjoinRoot.of (Module48.chartEquation P)).Finite := by
  change (algebraMap K[X] (Module48.ChartRing P)).Finite
  exact RingHom.finite_algebraMap.mpr (chart_finite P)

/-- The genuine affine line over K. -/
def affineLine : Scheme.{u} := Spec (CommRingCat.of K[X])

/-- Projection on the base coordinate; the construction also applies
to P.reverse on the infinity chart. -/
def chartProjection : Module50.affineChart P ⟶ affineLine (K := K) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.of (Module48.chartEquation P)))

theorem chartProjection_finite : IsFinite (chartProjection P) := by
  unfold chartProjection
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom
    (AdjoinRoot.of (Module48.chartEquation P)))).mpr (chart_finite_ringHom P)

theorem chartProjection_proper : IsProper (chartProjection P) := by
  letI : IsFinite (chartProjection P) := chartProjection_finite P
  infer_instance

/-- The preimage of the punctured base line is exactly the principal
open used to glue the quadratic charts. -/
theorem chartProjection_preimage :
    (chartProjection P) ⁻¹ᵁ
      (PrimeSpectrum.basicOpen (X : K[X])) =
        PrimeSpectrum.basicOpen (Module48.chartZ P) := by
  unfold chartProjection
  exact SpecMap_preimage_basicOpen _ _

end
end PaperIIClean.Module51

#print axioms PaperIIClean.Module51.quadraticBasis
#print axioms PaperIIClean.Module51.chart_finite_ringHom
#print axioms PaperIIClean.Module51.chartProjection_finite
#print axioms PaperIIClean.Module51.chartProjection_proper
#print axioms PaperIIClean.Module51.chartProjection_preimage


/-! Module 51 continued: the common base localization and reciprocal
coordinate automorphism. The chart projections commute with the
transition on the base; the subsequent gluing step uses these exact
ring maps. No global finiteness is asserted here. -/
namespace PaperIIClean.Module51
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K]

abbrev BaseOverlap (K : Type u) [Field K] :=
  Localization.Away (X : K[X])

def baseZ : BaseOverlap K :=
  algebraMap K[X] (BaseOverlap K) X

def baseInvZ : BaseOverlap K :=
  IsLocalization.Away.invSelf (S := BaseOverlap K) (X : K[X])

theorem base_mul_inv : baseZ (K := K) * baseInvZ (K := K) = 1 :=
  IsLocalization.Away.mul_invSelf (S := BaseOverlap K) (X : K[X])

def baseConstants : K →+* BaseOverlap K :=
  (algebraMap K[X] (BaseOverlap K)).comp (C : K →+* K[X])

def baseReciprocalPoly : K[X] →+* BaseOverlap K :=
  eval₂RingHom (baseConstants (K := K)) (baseInvZ (K := K))

theorem baseReciprocalPoly_X :
    baseReciprocalPoly (K := K) X = baseInvZ (K := K) := by
  simp [baseReciprocalPoly]

def baseReciprocal : BaseOverlap K →+* BaseOverlap K :=
  Localization.awayLift (baseReciprocalPoly (K := K)) X (by
    rw [baseReciprocalPoly_X]
    exact isUnit_iff_exists_inv.mpr ⟨baseZ (K := K), by
      rw [mul_comm]
      exact base_mul_inv (K := K)⟩)

theorem baseReciprocal_Z :
    baseReciprocal (K := K) (baseZ (K := K)) = baseInvZ (K := K) := by
  unfold baseReciprocal baseZ
  rw [IsLocalization.Away.lift_eq, baseReciprocalPoly_X]

theorem baseReciprocal_constants (k : K) :
    baseReciprocal (K := K) (baseConstants k) = baseConstants k := by
  change baseReciprocal (K := K) (algebraMap K[X] (BaseOverlap K) (C k)) = _
  unfold baseReciprocal
  rw [IsLocalization.Away.lift_eq]
  simp [baseReciprocalPoly]

theorem baseReciprocal_inv :
    baseReciprocal (K := K) (baseInvZ (K := K)) = baseZ (K := K) := by
  let f := baseReciprocal (K := K)
  have h : baseInvZ (K := K) * f (baseInvZ (K := K)) = 1 := by
    change baseInvZ (K := K) * baseReciprocal (K := K) (baseInvZ (K := K)) = 1
    calc
      _ = baseReciprocal (K := K) (baseZ (K := K)) *
          baseReciprocal (K := K) (baseInvZ (K := K)) :=
        congrArg (fun z : BaseOverlap K => z * baseReciprocal (K := K) (baseInvZ (K := K)))
          (baseReciprocal_Z (K := K)).symm
      _ = baseReciprocal (K := K) (baseZ (K := K) * baseInvZ (K := K)) :=
        (map_mul (baseReciprocal (K := K)) _ _).symm
      _ = 1 := by rw [base_mul_inv, map_one]
  change f (baseInvZ (K := K)) = baseZ (K := K)
  calc
    _ = 1 * f (baseInvZ (K := K)) := (one_mul _).symm
    _ = (baseZ (K := K) * baseInvZ (K := K)) * f (baseInvZ (K := K)) := by
      rw [base_mul_inv]
    _ = baseZ (K := K) * (baseInvZ (K := K) * f (baseInvZ (K := K))) := by ring
    _ = baseZ (K := K) := by rw [h,mul_one]

theorem baseReciprocal_square :
    (baseReciprocal (K := K)).comp (baseReciprocal (K := K)) =
      RingHom.id (BaseOverlap K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
  apply Polynomial.ringHom_ext
  · intro k
    change baseReciprocal (K := K) (baseReciprocal (K := K) (baseConstants k)) =
      baseConstants k
    rw [baseReciprocal_constants,baseReciprocal_constants]
  · change baseReciprocal (K := K) (baseReciprocal (K := K) (baseZ (K := K))) =
      baseZ (K := K)
    rw [baseReciprocal_Z,baseReciprocal_inv]

def baseReciprocalEquiv : BaseOverlap K ≃+* BaseOverlap K :=
  RingEquiv.ofRingHom (baseReciprocal (K := K)) (baseReciprocal (K := K))
    (baseReciprocal_square (K := K)) (baseReciprocal_square (K := K))

variable (P : K[X])

def baseChartRingMap : K[X] →+* Module49.ChartOverlap P :=
  (algebraMap (Module48.ChartRing P) (Module49.ChartOverlap P)).comp
    (AdjoinRoot.of (Module48.chartEquation P))

/-- The base projection on the actual common principal open. -/
def baseOverlapRingMap : BaseOverlap K →+* Module49.ChartOverlap P :=
  Localization.awayLift (baseChartRingMap P) X
    (isUnit_iff_exists_inv.mpr ⟨Module49.overlapInvZ P, Module49.overlapZ_mul_inv P⟩)

theorem baseOverlapRingMap_Z :
    baseOverlapRingMap P (baseZ (K := K)) = Module49.overlapZ P := by
  unfold baseOverlapRingMap baseZ
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem baseOverlapRingMap_constants (k : K) :
    baseOverlapRingMap P (baseConstants k) = Module49.overlapConstants P k := by
  change baseOverlapRingMap P (algebraMap K[X] (BaseOverlap K) (C k)) = _
  unfold baseOverlapRingMap
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem baseOverlapRingMap_inv :
    baseOverlapRingMap P (baseInvZ (K := K)) = Module49.overlapInvZ P := by
  let f := baseOverlapRingMap P
  have h : Module49.overlapZ P * f (baseInvZ (K := K)) = 1 := by
    change Module49.overlapZ P * baseOverlapRingMap P (baseInvZ (K := K)) = 1
    rw [← baseOverlapRingMap_Z,← map_mul,base_mul_inv,map_one]
  change f (baseInvZ (K := K)) = Module49.overlapInvZ P
  calc
    _ = 1 * f (baseInvZ (K := K)) := (one_mul _).symm
    _ = (Module49.overlapZ P * Module49.overlapInvZ P) * f (baseInvZ (K := K)) := by
      rw [Module49.overlapZ_mul_inv]
    _ = Module49.overlapInvZ P * (Module49.overlapZ P * f (baseInvZ (K := K))) := by ring
    _ = Module49.overlapInvZ P := by rw [h,mul_one]

/-- The actual localized chart projections respect base inversion.
This is the commutative square needed to glue the projection. -/
theorem overlap_projection_compatibility (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    (Module49.infinityOverlapToFinite P g hd).comp (baseOverlapRingMap P.reverse) =
      (baseOverlapRingMap P).comp (baseReciprocal (K := K)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
  apply Polynomial.ringHom_ext
  · intro k
    change Module49.infinityOverlapToFinite P g hd
      (baseOverlapRingMap P.reverse (baseConstants k)) =
        baseOverlapRingMap P (baseReciprocal (K := K) (baseConstants k))
    rw [baseOverlapRingMap_constants,Module49.forward_overlap_constants,
      baseReciprocal_constants,baseOverlapRingMap_constants]
  · change Module49.infinityOverlapToFinite P g hd
      (baseOverlapRingMap P.reverse (baseZ (K := K))) =
        baseOverlapRingMap P (baseReciprocal (K := K) (baseZ (K := K)))
    rw [baseOverlapRingMap_Z,Module49.forward_overlap_Z,baseReciprocal_Z,
      baseOverlapRingMap_inv]

end
end PaperIIClean.Module51

#print axioms PaperIIClean.Module51.baseReciprocal_square
#print axioms PaperIIClean.Module51.baseReciprocalEquiv
#print axioms PaperIIClean.Module51.baseOverlapRingMap
#print axioms PaperIIClean.Module51.overlap_projection_compatibility


/-! Module 51 continued: glue the two affine base lines by inversion,
and descend the compatible quadratic chart projections. The
identification with projective space and the global finite property
are separate obligations. -/
namespace PaperIIClean.Module51
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K]

def baseOpenScheme : Scheme.{u} := Spec (CommRingCat.of (BaseOverlap K))

def baseOpenInclusion : baseOpenScheme (K := K) ⟶ affineLine (K := K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (BaseOverlap K)))

set_option maxHeartbeats 2000000 in
instance baseOpenInclusion_open : IsOpenImmersion (baseOpenInclusion (K := K)) := by
  exact AlgebraicGeometry.Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of K[X]) (X : K[X])

def baseTransition : baseOpenScheme (K := K) ⟶ baseOpenScheme (K := K) :=
  Spec.map (CommRingCat.ofHom (baseReciprocal (K := K)))

instance baseTransition_iso : IsIso (baseTransition (K := K)) := by
  let e := baseReciprocalEquiv (K := K)
  letI : IsIso (CommRingCat.ofHom e.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  change IsIso (Spec.map (CommRingCat.ofHom e.toRingHom))
  infer_instance

abbrev baseCharts (_ : Bool) : Scheme.{u} := affineLine (K := K)

def baseMaps : ∀ b : Bool, baseOpenScheme (K := K) ⟶ baseCharts (K := K) b
  | false => baseOpenInclusion (K := K)
  | true => baseTransition (K := K) ≫ baseOpenInclusion (K := K)

instance baseMaps_open (b : Bool) : IsOpenImmersion (baseMaps (K := K) b) := by
  cases b
  · exact baseOpenInclusion_open (K := K)
  · letI : IsOpenImmersion (baseTransition (K := K)) := inferInstance
    exact IsOpenImmersion.comp (baseTransition (K := K)) (baseOpenInclusion (K := K))

def baseDiagram : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan (baseOpenScheme (K := K)) (baseCharts (K := K))
    (baseMaps (K := K))

instance baseDiagram_open {i j : WidePushoutShape Bool} (f : i ⟶ j) :
    IsOpenImmersion ((baseDiagram (K := K)).map f) := by
  change WidePushoutShape.Hom i j at f
  cases f with
  | id i =>
    change IsOpenImmersion (𝟙 ((baseDiagram (K := K)).obj i))
    infer_instance
  | init b => exact baseMaps_open (K := K) b

/-- The two standard affine lines glued by the reciprocal coordinate.
This construction will subsequently be compared with Mathlib's projective space. -/
def gluedBaseLine : Scheme.{u} := colimit (baseDiagram (K := K))

def baseChartImmersion (b : Bool) : baseCharts (K := K) b ⟶ gluedBaseLine (K := K) :=
  colimit.ι (baseDiagram (K := K)) (some b)

theorem base_gluing_condition :
    baseOpenInclusion (K := K) ≫ baseChartImmersion (K := K) false =
      baseMaps (K := K) true ≫ baseChartImmersion (K := K) true := by
  exact (colimit.w (baseDiagram (K := K)) (WidePushoutShape.Hom.init false)).trans
    (colimit.w (baseDiagram (K := K)) (WidePushoutShape.Hom.init true)).symm

variable (P : K[X])

def overlapProjection : Module50.overlapScheme P ⟶ baseOpenScheme (K := K) :=
  Spec.map (CommRingCat.ofHom (baseOverlapRingMap P))

/-- Contravariant Spec sends equality of the two ring composites to
equality of the corresponding scheme composites. -/
private theorem spec_square {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* D) (h : A →+* C) (k : C →+* D)
    (e : g.comp f = k.comp h) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom k) ≫ Spec.map (CommRingCat.ofHom h) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, e]

theorem finite_projection_square :
    Module50.overlapInclusion P ≫ chartProjection P =
      overlapProjection P ≫ baseOpenInclusion (K := K) := by
  apply spec_square
  change baseChartRingMap P =
    (baseOverlapRingMap P).comp (algebraMap K[X] (BaseOverlap K))
  symm
  apply RingHom.ext
  intro a
  change baseOverlapRingMap P (algebraMap K[X] (BaseOverlap K) a) =
    baseChartRingMap P a
  unfold baseOverlapRingMap
  rw [IsLocalization.Away.lift_eq]

theorem transition_projection_square (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    Module50.overlapTransition P g hd ≫ overlapProjection P.reverse =
      overlapProjection P ≫ baseTransition (K := K) := by
  exact spec_square (baseOverlapRingMap P.reverse)
    (Module49.infinityOverlapToFinite P g hd) (baseReciprocal (K := K))
    (baseOverlapRingMap P) (overlap_projection_compatibility P g hd)

theorem infinity_projection_square (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    Module50.infinityInclusion P g hd ≫ chartProjection P.reverse =
      overlapProjection P ≫ baseMaps (K := K) true := by
  change (Module50.overlapTransition P g hd ≫ Module50.overlapInclusion P.reverse) ≫
    chartProjection P.reverse = overlapProjection P ≫
      (baseTransition (K := K) ≫ baseOpenInclusion (K := K))
  rw [Category.assoc, finite_projection_square, ← Category.assoc,
    transition_projection_square, Category.assoc]

def chartToBase (b : Bool) : Module50.charts P b ⟶ gluedBaseLine (K := K) :=
  match b with
  | false => chartProjection P ≫ baseChartImmersion (K := K) false
  | true => chartProjection P.reverse ≫ baseChartImmersion (K := K) true

def overlapToBase : Module50.overlapScheme P ⟶ gluedBaseLine (K := K) :=
  overlapProjection P ≫ baseOpenInclusion (K := K) ≫ baseChartImmersion (K := K) false

theorem chartToBase_compatible (g : ℕ) (hd : P.natDegree = 2*(g+1)) (b : Bool) :
    Module50.overlapMaps P g hd b ≫ chartToBase P b = overlapToBase P := by
  cases b
  · change Module50.overlapInclusion P ≫ (chartProjection P ≫ baseChartImmersion (K := K) false) =
      overlapProjection P ≫ (baseOpenInclusion (K := K) ≫ baseChartImmersion (K := K) false)
    rw [← Category.assoc, finite_projection_square, Category.assoc]
  · change Module50.infinityInclusion P g hd ≫
      (chartProjection P.reverse ≫ baseChartImmersion (K := K) true) =
      overlapProjection P ≫ (baseOpenInclusion (K := K) ≫ baseChartImmersion (K := K) false)
    rw [← Category.assoc, infinity_projection_square, Category.assoc, ← base_gluing_condition]

/-- The actual global projection descended from the two affine
projections, with the base realized by reciprocal-coordinate gluing. -/
def globalProjection (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    Module50.hyperellipticScheme P g hd ⟶ gluedBaseLine (K := K) :=
  colimit.desc (Module50.chartDiagram P g hd)
    (WidePushoutShape.mkCocone (F := Module50.chartDiagram P g hd)
      (overlapToBase P) (chartToBase P) (chartToBase_compatible P g hd))

theorem globalProjection_on_chart (g : ℕ) (hd : P.natDegree = 2*(g+1)) (b : Bool) :
    Module50.chartImmersion P g hd b ≫ globalProjection P g hd = chartToBase P b :=
  colimit.ι_desc (WidePushoutShape.mkCocone (F := Module50.chartDiagram P g hd)
    (overlapToBase P) (chartToBase P) (chartToBase_compatible P g hd)) (some b)

end
end PaperIIClean.Module51

#print axioms PaperIIClean.Module51.gluedBaseLine
#print axioms PaperIIClean.Module51.transition_projection_square
#print axioms PaperIIClean.Module51.globalProjection
#print axioms PaperIIClean.Module51.globalProjection_on_chart


/-! Module 51 continued: the precise chart intersections and the
inverse images of the punctured affine lines. These are prerequisites
for proving that the global projection has Cartesian chart squares. -/
namespace PaperIIClean.Module51
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u

private theorem wideSpan_some_hom_eq {b c : Bool}
    (f : WidePushoutShape.Hom (some b) (some c)) : b = c := by
  cases f
  rfl

/-- Distinct outer charts of a wide-span gluing intersect only along
the central scheme. This uses the actual colimit of open immersions. -/
theorem wideSpan_cross_overlap (F : WidePushoutShape Bool ⥤ Scheme.{u})
    [∀ {i j : WidePushoutShape Bool} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    {b c : Bool} (hbc : b ≠ c) {x : F.obj (some b)} {y : F.obj (some c)}
    (h : colimit.ι F (some b) x = colimit.ι F (some c) y) :
    ∃ z : F.obj none, F.map (WidePushoutShape.Hom.init b) z = x ∧
      F.map (WidePushoutShape.Hom.init c) z = y := by
  obtain ⟨k,fi,fj,z,hx,hy⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp h
  cases k with
  | none =>
    have hi : fi = WidePushoutShape.Hom.init b := Subsingleton.elim _ _
    have hj : fj = WidePushoutShape.Hom.init c := Subsingleton.elim _ _
    exact ⟨z,hi ▸ hx,hj ▸ hy⟩
  | some d =>
    have hb : d = b := wideSpan_some_hom_eq fi
    have hc : d = c := wideSpan_some_hom_eq fj
    exact (hbc (hb.symm.trans hc)).elim

variable {K : Type u} [Field K]

instance baseChartImmersion_open (b : Bool) :
    IsOpenImmersion (baseChartImmersion (K := K) b) := by
  let U := Scheme.IsLocallyDirected.openCover (baseDiagram (K := K))
  exact U.map_prop (some b)

theorem base_charts_cover (x : gluedBaseLine (K := K)) :
    ∃ b : Bool, ∃ y : affineLine (K := K), baseChartImmersion (K := K) b y = x := by
  obtain ⟨i,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (baseDiagram (K := K)) x
  cases i with
  | none =>
    refine ⟨false,baseOpenInclusion (K := K) y,?_⟩
    have h := colimit.w (baseDiagram (K := K)) (WidePushoutShape.Hom.init false)
    change baseOpenInclusion (K := K) ≫ baseChartImmersion (K := K) false =
      colimit.ι (baseDiagram (K := K)) none at h
    have he := congrArg (fun k : baseOpenScheme (K := K) ⟶ gluedBaseLine (K := K) => k y) h
    exact he.trans hy
  | some b => exact ⟨b,y,hy⟩

theorem base_cross_overlap {b c : Bool} (hbc : b ≠ c)
    {x y : affineLine (K := K)}
    (h : baseChartImmersion (K := K) b x = baseChartImmersion (K := K) c y) :
    ∃ z : baseOpenScheme (K := K),
      baseMaps (K := K) b z = x ∧ baseMaps (K := K) c z = y := by
  exact wideSpan_cross_overlap (baseDiagram (K := K)) hbc h

theorem baseOpenInclusion_range :
    (baseOpenInclusion (K := K)).opensRange = PrimeSpectrum.basicOpen (X : K[X]) := by
  exact Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of K[X]) (X : K[X])

theorem baseMaps_range (b : Bool) :
    (baseMaps (K := K) b).opensRange = PrimeSpectrum.basicOpen (X : K[X]) := by
  cases b
  · exact baseOpenInclusion_range (K := K)
  · change (baseTransition (K := K) ≫ baseOpenInclusion (K := K)).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact baseOpenInclusion_range (K := K)

variable (P : K[X])

theorem overlapInclusion_range :
    (Module50.overlapInclusion P).opensRange =
      PrimeSpectrum.basicOpen (Module48.chartZ P) := by
  exact Scheme.Hom.opensRange_localizationAway
    (R := CommRingCat.of (Module48.ChartRing P)) (Module48.chartZ P)

theorem infinityInclusion_range (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    (Module50.infinityInclusion P g hd).opensRange =
      PrimeSpectrum.basicOpen (Module48.chartZ P.reverse) := by
  change (Module50.overlapTransition P g hd ≫
    Module50.overlapInclusion P.reverse).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact overlapInclusion_range P.reverse

/-- The finite chart projection takes the inverse image of the
punctured base line to exactly the gluing open, not merely a subset. -/
theorem finite_projection_overlap_preimage :
    (chartProjection P) ⁻¹ᵁ (baseMaps (K := K) false).opensRange =
      (Module50.overlapInclusion P).opensRange := by
  rw [baseMaps_range, chartProjection_preimage, overlapInclusion_range]

/-- The corresponding exact inverse-image statement on the infinity
chart; inversion is an isomorphism of the common open. -/
theorem infinity_projection_overlap_preimage (g : ℕ)
    (hd : P.natDegree = 2*(g+1)) :
    (chartProjection P.reverse) ⁻¹ᵁ (baseMaps (K := K) true).opensRange =
      (Module50.infinityInclusion P g hd).opensRange := by
  rw [baseMaps_range, chartProjection_preimage, infinityInclusion_range]

end
end PaperIIClean.Module51

#print axioms PaperIIClean.Module51.wideSpan_cross_overlap
#print axioms PaperIIClean.Module51.base_charts_cover
#print axioms PaperIIClean.Module51.base_cross_overlap
#print axioms PaperIIClean.Module51.finite_projection_overlap_preimage
#print axioms PaperIIClean.Module51.infinity_projection_overlap_preimage


/-! Module 51 continued: exact Cartesian chart squares and the
global finite morphism. The proof uses the two chart covering and
the verified preimages of the gluing opens. -/
namespace PaperIIClean.Module51
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] (P : K[X])

def projectionOnChart (b : Bool) : Module50.charts P b ⟶ affineLine (K := K) :=
  match b with
  | false => chartProjection P
  | true => chartProjection P.reverse

theorem projectionOnChart_finite (b : Bool) : IsFinite (projectionOnChart P b) := by
  cases b
  · exact chartProjection_finite P
  · exact chartProjection_finite P.reverse

theorem projectionOnChart_comm (g : ℕ) (hd : P.natDegree = 2*(g+1)) (b : Bool) :
    Module50.chartImmersion P g hd b ≫ globalProjection P g hd =
      projectionOnChart P b ≫ baseChartImmersion (K := K) b := by
  cases b
  · exact globalProjection_on_chart P g hd false
  · exact globalProjection_on_chart P g hd true

theorem projectionOnChart_apply (g : ℕ) (hd : P.natDegree = 2*(g+1))
    (b : Bool) (x : Module50.charts P b) :
    globalProjection P g hd (Module50.chartImmersion P g hd b x) =
      baseChartImmersion (K := K) b (projectionOnChart P b x) :=
  congrArg (fun k : Module50.charts P b ⟶ gluedBaseLine (K := K) => k x)
    (projectionOnChart_comm P g hd b)

theorem projectionOnChart_overlap_preimage (g : ℕ) (hd : P.natDegree = 2*(g+1))
    (b : Bool) :
    (projectionOnChart P b) ⁻¹ᵁ (baseMaps (K := K) b).opensRange =
      (Module50.overlapMaps P g hd b).opensRange := by
  cases b
  · exact finite_projection_overlap_preimage P
  · exact infinity_projection_overlap_preimage P g hd

theorem curve_overlap_point (g : ℕ) (hd : P.natDegree = 2*(g+1))
    (b c : Bool) (z : Module50.overlapScheme P) :
    Module50.chartImmersion P g hd b (Module50.overlapMaps P g hd b z) =
      Module50.chartImmersion P g hd c (Module50.overlapMaps P g hd c z) := by
  have hb : Module50.overlapMaps P g hd b ≫ Module50.chartImmersion P g hd b =
      colimit.ι (Module50.chartDiagram P g hd) none :=
    colimit.w (Module50.chartDiagram P g hd) (WidePushoutShape.Hom.init b)
  have hc : Module50.overlapMaps P g hd c ≫ Module50.chartImmersion P g hd c =
      colimit.ι (Module50.chartDiagram P g hd) none :=
    colimit.w (Module50.chartDiagram P g hd) (WidePushoutShape.Hom.init c)
  exact congrArg (fun k : Module50.overlapScheme P ⟶
    Module50.hyperellipticScheme P g hd => k z) (hb.trans hc.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The full inverse image of each base chart equals the corresponding
curve chart. In the other chart, a point must lie in the overlap. -/
theorem globalProjection_chart_preimage (g : ℕ) (hd : P.natDegree = 2*(g+1))
    (b : Bool) :
    (globalProjection P g hd) ⁻¹ᵁ (baseChartImmersion (K := K) b).opensRange =
      (Module50.chartImmersion P g hd b).opensRange := by
  apply TopologicalSpace.Opens.ext
  ext x
  change (∃ a : affineLine (K := K), baseChartImmersion (K := K) b a =
      globalProjection P g hd x) ↔
    (∃ y : Module50.charts P b, Module50.chartImmersion P g hd b y = x)
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨c,y,hy⟩ := Module50.charts_cover P g hd x
    by_cases hbc : b = c
    · subst c
      exact ⟨y,hy⟩
    · have he : baseChartImmersion (K := K) b a =
          baseChartImmersion (K := K) c (projectionOnChart P c y) :=
        ha.trans ((congrArg (fun t : Module50.hyperellipticScheme P g hd =>
          globalProjection P g hd t) hy).symm.trans
          (projectionOnChart_apply P g hd c y))
      obtain ⟨z,_,hz⟩ := base_cross_overlap (K := K) hbc he
      have hm : projectionOnChart P c y ∈ (baseMaps (K := K) c).opensRange :=
        ⟨z,hz⟩
      change y ∈ (projectionOnChart P c) ⁻¹ᵁ (baseMaps (K := K) c).opensRange at hm
      rw [projectionOnChart_overlap_preimage P g hd c] at hm
      obtain ⟨w,hw⟩ := Scheme.Hom.mem_opensRange.mp hm
      refine ⟨Module50.overlapMaps P g hd b w,?_⟩
      exact (curve_overlap_point P g hd b c w).trans
        ((congrArg (fun t : Module50.charts P c =>
          Module50.chartImmersion P g hd c t) hw).trans hy)
  · rintro ⟨y,hy⟩
    exact ⟨projectionOnChart P b y,
      (projectionOnChart_apply P g hd b y).symm.trans
        (congrArg (fun t : Module50.hyperellipticScheme P g hd =>
          globalProjection P g hd t) hy)⟩

theorem globalProjection_cartesian (g : ℕ) (hd : P.natDegree = 2*(g+1)) (b : Bool) :
    IsPullback (projectionOnChart P b) (Module50.chartImmersion P g hd b)
      (baseChartImmersion (K := K) b) (globalProjection P g hd) :=
  IsOpenImmersion.isPullback _ _ _ _ (projectionOnChart_comm P g hd b)
    (globalProjection_chart_preimage P g hd b)

def twoBaseOpenCover : (gluedBaseLine (K := K)).OpenCover where
  I₀ := Bool
  X := baseCharts (K := K)
  f := baseChartImmersion (K := K)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => by
      obtain ⟨b,y,hy⟩ := base_charts_cover (K := K) x
      exact ⟨b,y,hy⟩, fun b => baseChartImmersion_open (K := K) b⟩

set_option backward.isDefEq.respectTransparency false in
/-- Finiteness of the actual global morphism is local on the base;
the two pullbacks are the finite quadratic affine morphisms. -/
theorem globalProjection_finite (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    IsFinite (globalProjection P g hd) := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite)
    (twoBaseOpenCover (K := K))]
  intro b
  rw [Scheme.Cover.pullbackHom]
  change Bool at b
  change IsFinite (pullback.snd (globalProjection P g hd) (baseChartImmersion (K := K) b))
  rw [← (globalProjection_cartesian P g hd b).flip.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite)]
  exact projectionOnChart_finite P b

theorem globalProjection_proper (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    IsProper (globalProjection P g hd) := by
  letI : IsFinite (globalProjection P g hd) := globalProjection_finite P g hd
  infer_instance

end
end PaperIIClean.Module51

#print axioms PaperIIClean.Module51.globalProjection_chart_preimage
#print axioms PaperIIClean.Module51.globalProjection_cartesian
#print axioms PaperIIClean.Module51.globalProjection_finite
#print axioms PaperIIClean.Module51.globalProjection_proper


/-! Module 52: algebraic Jacobian criterion inputs. The derivatives
generate the unit ideal in the genuine affine coordinate algebra.
This is stronger than nonvanishing at K-rational points; the
scheme-theoretic smoothness and genus statements remain separate. -/
namespace PaperIIClean.Module52
open Polynomial
noncomputable section
variable {K : Type*} [Field K] (P : K[X])

def chartDerivativeZ : Module48.ChartRing P :=
  AdjoinRoot.of (Module48.chartEquation P) P.derivative

def chartDerivativeW : Module48.ChartRing P :=
  algebraMap K (Module48.ChartRing P) 2 * Module48.chartW P

/-- A Bezout identity in the actual quotient coordinate algebra:
the two Jacobian partials generate the unit ideal. -/
theorem chart_partials_coprime (hs : P.Separable) (h2 : (2 : K) ≠ 0) :
    IsCoprime (chartDerivativeW P) (chartDerivativeZ P) := by
  obtain ⟨a,b,hab⟩ := (Polynomial.separable_def P).mp hs
  let i : K[X] →+* Module48.ChartRing P := AdjoinRoot.of (Module48.chartEquation P)
  let w := Module48.chartW P
  let q : Module48.ChartRing P := algebraMap K (Module48.ChartRing P) (2 : K)⁻¹
  have hq : q * algebraMap K (Module48.ChartRing P) (2 : K) = 1 := by
    dsimp [q]
    rw [← map_mul, inv_mul_cancel₀ h2, map_one]
  have he : i a * w^2 + i b * i P.derivative = 1 := by
    have h := congrArg i hab
    rw [map_add,map_mul,map_mul,map_one] at h
    change i a * i P + i b * i P.derivative = 1 at h
    have hr : w^2 = i P := Module48.chart_relation P
    rw [hr]
    exact h
  refine ⟨i a * w * q, i b, ?_⟩
  change (i a * w * q) * (algebraMap K (Module48.ChartRing P) (2 : K) * w) +
    i b * i P.derivative = 1
  calc
    _ = i a * w^2 * (q * algebraMap K (Module48.ChartRing P) (2 : K)) +
        i b * i P.derivative := by ring
    _ = 1 := by rw [hq,mul_one,he]

end
end PaperIIClean.Module52

#print axioms PaperIIClean.Module52.chart_partials_coprime


/-! Module 52 continued: the infinitesimal lifting calculation for
the quadratic plane equation. It is performed over an arbitrary
commutative ring with a square-zero ideal, not just over field-valued
points. -/
namespace PaperIIClean.Module52
open Polynomial
noncomputable section

variable {B : Type*} [CommRing B]

/-- Correct arbitrary lifts of both coordinates modulo a square-zero
ideal. The lifted Bezout identity supplies a first-order correction
which makes the equation hold exactly. -/
theorem quadratic_square_zero_correction (Q : B[X]) (I : Ideal B)
    (hI : I^2 = ⊥) (z w a b : B)
    (he : w^2 - Q.eval z ∈ I)
    (hbez : 1 - (a * (2*w) + b * Q.derivative.eval z) ∈ I) :
    ∃ z' w' : B, z' - z ∈ I ∧ w' - w ∈ I ∧ w'^2 = Q.eval z' := by
  let e := w^2 - Q.eval z
  have he' : e ∈ I := he
  have hz : e*b ∈ I := I.mul_mem_right b he'
  have hw : -(e*a) ∈ I := I.neg_mem (I.mul_mem_right a he')
  have hz2 : (e*b)^2 = 0 := by
    have h := Ideal.pow_mem_pow hz 2
    rw [hI] at h
    exact Ideal.mem_bot.mp h
  have hw2 : (-(e*a))^2 = 0 := by
    have h := Ideal.pow_mem_pow hw 2
    rw [hI] at h
    exact Ideal.mem_bot.mp h
  have hprod : e * (1 - (a * (2*w) + b * Q.derivative.eval z)) = 0 := by
    have h := Ideal.mul_mem_mul he' hbez
    rw [← pow_two, hI] at h
    exact Ideal.mem_bot.mp h
  refine ⟨z+e*b,w+(-(e*a)),?_,?_,?_⟩
  · convert hz using 1 <;> ring
  · convert hw using 1 <;> ring
  · rw [Polynomial.eval_add_of_sq_eq_zero Q z (e*b) hz2]
    have heq : w^2 - Q.eval z = e := rfl
    have hh : (w + -(e*a))^2 - (Q.eval z + Q.derivative.eval z * (e*b)) =
        e * (1 - (a * (2*w) + b * Q.derivative.eval z)) := by
      linear_combination heq + hw2
    exact sub_eq_zero.mp (hh.trans hprod)

end
end PaperIIClean.Module52

#print axioms PaperIIClean.Module52.quadratic_square_zero_correction


/-! Module 52 continued: formal smoothness of the genuine chart
algebra over the field via the square-zero lifting criterion. -/
namespace PaperIIClean.Module52
open Polynomial
noncomputable section
universe u
variable {K : Type u} [Field K] (P : K[X])

private theorem chart_aeval_Z (p : K[X]) :
    aeval (Module48.chartZ P) p = AdjoinRoot.of (Module48.chartEquation P) p := by
  have h : aeval (Module48.chartZ P) =
      AdjoinRoot.ofAlgHom K (Module48.chartEquation P) :=
    Polynomial.algHom_ext (by simp [Module48.chartZ])
  exact AlgHom.congr_fun h p

set_option maxHeartbeats 2000000 in
theorem chart_formallySmooth (hs : P.Separable) (h2 : (2 : K) ≠ 0) :
    Algebra.FormallySmooth K (Module48.ChartRing P) := by
  apply (Algebra.FormallySmooth.iff_comp_surjective).mpr
  intro B _ _ I hI f
  let m : B →ₐ[K] B ⧸ I := Ideal.Quotient.mkₐ K I
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (f (Module48.chartZ P))
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (f (Module48.chartW P))
  obtain ⟨a0,b0,hab⟩ := chart_partials_coprime P hs h2
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (f a0)
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f b0)
  change m z = f (Module48.chartZ P) at hz
  change m w = f (Module48.chartW P) at hw
  change m a = f a0 at ha
  change m b = f b0 at hb
  let Q := P.map (algebraMap K B)
  have hval (p : K[X]) :
      m ((p.map (algebraMap K B)).eval z) =
        f (AdjoinRoot.of (Module48.chartEquation P) p) := by
    rw [eval_map_algebraMap, ← Polynomial.aeval_algHom_apply, hz,
      Polynomial.aeval_algHom_apply, chart_aeval_Z]
  have he : w^2 - Q.eval z ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m (w^2 - Q.eval z) = 0
    rw [map_sub,map_pow,hw,hval P, ← map_pow, Module48.chart_relation, sub_self]
  have hbez : 1 - (a * (2*w) + b * Q.derivative.eval z) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m (1 - (a * (2*w) + b * Q.derivative.eval z)) = 0
    have h := congrArg f hab
    rw [map_add,map_mul,map_mul,map_one] at h
    unfold chartDerivativeW chartDerivativeZ at h
    rw [map_mul, f.commutes, map_ofNat] at h
    rw [map_sub,map_one,map_add,map_mul,map_mul,map_mul,map_ofNat,ha,hb,hw,
      show Q.derivative = P.derivative.map (algebraMap K B) from
        by simp [Q],hval P.derivative]
    exact sub_eq_zero.mpr h.symm
  obtain ⟨z',w',hz',hw',he'⟩ :=
    quadratic_square_zero_correction Q I hI z w a b he hbez
  have hzz : m z' = m z := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hz'
    change m (z' - z) = 0 at h
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  have hww : m w' = m w := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hw'
    change m (w' - w) = 0 at h
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  have hr : (Module48.chartEquation P).eval₂ (aeval z').toRingHom w' = 0 := by
    simp only [Module48.chartEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
      AlgHom.coe_toRingHom]
    rw [he']
    exact sub_eq_zero.mpr (by simp [Q, eval_map_algebraMap])
  let l : Module48.ChartRing P →ₐ[K] B :=
    AdjoinRoot.liftAlgHom (Module48.chartEquation P) (aeval z') w' hr
  refine ⟨l,?_⟩
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    change m (l (Module48.chartZ P)) = f (Module48.chartZ P)
    have hl : l (Module48.chartZ P) = z' := by
      unfold l Module48.chartZ
      exact (AdjoinRoot.liftAlgHom_of (Module48.chartEquation P)
        (aeval z') w' hr (X : K[X])).trans (aeval_X z')
    rw [hl,hzz,hz]
  · change m (l (Module48.chartW P)) = f (Module48.chartW P)
    have hl : l (Module48.chartW P) = w' := by
      unfold l Module48.chartW
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [hl,hww,hw]

theorem chart_smooth (hs : P.Separable) (h2 : (2 : K) ≠ 0) :
    Algebra.Smooth K (Module48.ChartRing P) where
  formallySmooth := chart_formallySmooth P hs h2
  finitePresentation := inferInstance

end
end PaperIIClean.Module52

#print axioms PaperIIClean.Module52.chart_formallySmooth
#print axioms PaperIIClean.Module52.chart_smooth


/-! Module 52 continued: pass from the genuine smooth algebra to the
affine scheme over K. Then construct the structure morphism of the
glued hyperelliptic scheme over K and verify its chart restrictions.
The smoothness theorem below explicitly requires separability on
both charts; the reversed-polynomial condition is discharged separately. -/
namespace PaperIIClean.Module52
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] (P : K[X])

def chartStructure : Module50.affineChart P ⟶ Spec (CommRingCat.of K) :=
  Spec.algebraMap K (Module48.ChartRing P)

theorem chartStructure_smooth (hs : P.Separable) (h2 : (2 : K) ≠ 0) :
    Smooth (chartStructure P) := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (Module48.ChartRing P))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap K (Module48.ChartRing P)).Smooth
  exact RingHom.smooth_algebraMap.mpr (chart_smooth P hs h2)

def overlapStructure : Module50.overlapScheme P ⟶ Spec (CommRingCat.of K) :=
  Spec.algebraMap K (Module49.ChartOverlap P)

theorem overlap_structure_comm :
    Module50.overlapInclusion P ≫ chartStructure P = overlapStructure P := by
  change Spec.map (CommRingCat.ofHom (algebraMap (Module48.ChartRing P) (Module49.ChartOverlap P))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (Module48.ChartRing P))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Module49.ChartOverlap P)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] <;> rfl

theorem overlap_transition_structure_comm (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    Module50.overlapTransition P g hd ≫ overlapStructure P.reverse = overlapStructure P := by
  change Spec.map (CommRingCat.ofHom (Module49.infinityOverlapToFinite P g hd)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (Module49.ChartOverlap P.reverse))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Module49.ChartOverlap P)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change Module49.infinityOverlapToFinite P g hd
    (algebraMap K (Module49.ChartOverlap P.reverse) a) =
      algebraMap K (Module49.ChartOverlap P) a
  exact Module49.forward_overlap_constants P g hd a

def structureOnChart (b : Bool) : Module50.charts P b ⟶ Spec (CommRingCat.of K) :=
  match b with
  | false => chartStructure P
  | true => chartStructure P.reverse

theorem structureOnChart_compatible (g : ℕ) (hd : P.natDegree = 2*(g+1)) (b : Bool) :
    Module50.overlapMaps P g hd b ≫ structureOnChart P b = overlapStructure P := by
  cases b
  · exact overlap_structure_comm P
  · change (Module50.overlapTransition P g hd ≫ Module50.overlapInclusion P.reverse) ≫
      chartStructure P.reverse = overlapStructure P
    rw [Category.assoc, overlap_structure_comm, overlap_transition_structure_comm]

def curveStructure (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    Module50.hyperellipticScheme P g hd ⟶ Spec (CommRingCat.of K) :=
  colimit.desc (Module50.chartDiagram P g hd)
    (WidePushoutShape.mkCocone (F := Module50.chartDiagram P g hd)
      (overlapStructure P) (structureOnChart P) (structureOnChart_compatible P g hd))

theorem curveStructure_on_chart (g : ℕ) (hd : P.natDegree = 2*(g+1)) (b : Bool) :
    Module50.chartImmersion P g hd b ≫ curveStructure P g hd = structureOnChart P b :=
  colimit.ι_desc (WidePushoutShape.mkCocone (F := Module50.chartDiagram P g hd)
    (overlapStructure P) (structureOnChart P) (structureOnChart_compatible P g hd)) (some b)

def twoCurveOpenCover (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    (Module50.hyperellipticScheme P g hd).OpenCover where
  I₀ := Bool
  X := Module50.charts P
  f := Module50.chartImmersion P g hd
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => by
      obtain ⟨b,y,hy⟩ := Module50.charts_cover P g hd x
      exact ⟨b,y,hy⟩, fun b => Module50.chartImmersion_open P g hd b⟩

set_option backward.isDefEq.respectTransparency false in
theorem curveStructure_smooth_of_two_separable (g : ℕ) (hd : P.natDegree = 2*(g+1))
    (hs : P.Separable) (hs' : P.reverse.Separable) (h2 : (2 : K) ≠ 0) :
    Smooth (curveStructure P g hd) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (twoCurveOpenCover P g hd)]
  intro b
  change Bool at b
  change Smooth (Module50.chartImmersion P g hd b ≫ curveStructure P g hd)
  rw [curveStructure_on_chart]
  cases b
  · exact chartStructure_smooth P hs h2
  · exact chartStructure_smooth P.reverse hs' h2

end
end PaperIIClean.Module52

#print axioms PaperIIClean.Module52.chartStructure_smooth
#print axioms PaperIIClean.Module52.curveStructure
#print axioms PaperIIClean.Module52.curveStructure_on_chart
#print axioms PaperIIClean.Module52.curveStructure_smooth_of_two_separable


/-! Module 52 continued: squarefreeness survives reversal. A square
factor of the reverse has nonzero constant coefficient; reflection
with the original degree therefore transfers that square factor back
to the original polynomial, even if its trailing degree is positive. -/
namespace PaperIIClean.Module52
open Polynomial CategoryTheory AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] (P : K[X])

theorem reverse_separable_of_perfect [PerfectField K]
    (hm : P.Monic) (hs : P.Separable) : P.reverse.Separable := by
  apply PerfectField.separable_iff_squarefree.mpr
  intro q hq
  obtain ⟨r,hr⟩ := hq
  have hp : P.reverse ≠ 0 := Polynomial.reverse_eq_zero.not.mpr hm.ne_zero
  have hqne : q ≠ 0 := by
    intro h
    apply hp
    simp [hr,h]
  have hrne : r ≠ 0 := by
    intro h
    apply hp
    simp [hr,h]
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h
    have hc := congrArg (constantCoeff : K[X] →+* K) hr
    rw [map_mul, map_mul] at hc
    change P.reverse.coeff 0 = q.coeff 0 * q.coeff 0 * r.coeff 0 at hc
    simp only [coeff_zero_reverse, hm.leadingCoeff, h, zero_mul] at hc
    exact one_ne_zero hc
  have hqt : q.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hq0
  have hd : P.reverse.natDegree = (q.natDegree + q.natDegree) + r.natDegree := by
    rw [hr, natDegree_mul (mul_ne_zero hqne hqne) hrne, natDegree_mul hqne hqne]
  have hle : q.natDegree + q.natDegree + r.natDegree ≤ P.natDegree :=
    hd ▸ P.reverse_natDegree_le
  let n := P.natDegree - (q.natDegree + q.natDegree)
  have hnr : r.natDegree ≤ n := by dsimp [n]; omega
  have hsum : q.natDegree + q.natDegree + n = P.natDegree := by
    dsimp [n]; omega
  have hfac : P = q.reverse * q.reverse * r.reflect n := by
    calc
      P = P.reverse.reflect P.natDegree := by
        rw [Polynomial.reverse, reflect_reflect]
      _ = (q*q*r).reflect (q.natDegree + q.natDegree + n) := by
        rw [hsum,hr]
      _ = (q*q).reflect (q.natDegree + q.natDegree) * r.reflect n :=
        reflect_mul (q*q) r (by rw [natDegree_mul hqne hqne]) hnr
      _ = q.reverse * q.reverse * r.reflect n := by
        rw [reflect_mul q q le_rfl le_rfl]
        rfl
  have hu : IsUnit q.reverse :=
    isUnit_of_self_mul_dvd_separable hs ⟨r.reflect n,hfac⟩
  have hrev : q.reverse.natDegree = q.natDegree := by
    rw [reverse_natDegree,hqt,Nat.sub_zero]
  have hz : q.natDegree = 0 := by
    rw [← hrev]
    exact natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp hu)
  apply isUnit_iff_degree_eq_zero.mpr
  rw [degree_eq_natDegree hqne,hz]
  rfl

/-- Smoothness over the original perfect field, with no separate
separability hypothesis on the infinity chart. -/
theorem curveStructure_smooth (g : ℕ) (hd : P.natDegree = 2*(g+1))
    [PerfectField K] (hm : P.Monic) (hs : P.Separable) (h2 : (2 : K) ≠ 0) :
    Smooth (curveStructure P g hd) :=
  curveStructure_smooth_of_two_separable P g hd hs
    (reverse_separable_of_perfect P hm hs) h2

end
end PaperIIClean.Module52

#print axioms PaperIIClean.Module52.reverse_separable_of_perfect
#print axioms PaperIIClean.Module52.curveStructure_smooth


/-! Module 53: the base line and the factorization of the curve's
structure morphism. Properness over K will follow after establishing
properness of the glued base itself. -/
namespace PaperIIClean.Module53
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K]

def baseAffineStructure : Module51.affineLine (K := K) ⟶ Spec (CommRingCat.of K) :=
  Spec.algebraMap K K[X]

def baseOpenStructure : Module51.baseOpenScheme (K := K) ⟶ Spec (CommRingCat.of K) :=
  Spec.algebraMap K (Module51.BaseOverlap K)

theorem base_open_structure_comm :
    Module51.baseOpenInclusion (K := K) ≫ baseAffineStructure =
      baseOpenStructure (K := K) := by
  change Spec.map (CommRingCat.ofHom (algebraMap K[X] (Module51.BaseOverlap K))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K K[X])) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Module51.BaseOverlap K)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] <;> rfl

theorem base_transition_structure_comm :
    Module51.baseTransition (K := K) ≫ baseOpenStructure =
      baseOpenStructure (K := K) := by
  change Spec.map (CommRingCat.ofHom (Module51.baseReciprocal (K := K))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (Module51.BaseOverlap K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Module51.BaseOverlap K)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change Module51.baseReciprocal (K := K) (Module51.baseConstants a) =
    Module51.baseConstants a
  exact Module51.baseReciprocal_constants a

theorem base_structure_compatible (b : Bool) :
    Module51.baseMaps (K := K) b ≫ baseAffineStructure =
      baseOpenStructure (K := K) := by
  cases b
  · exact base_open_structure_comm (K := K)
  · change (Module51.baseTransition (K := K) ≫ Module51.baseOpenInclusion) ≫
      baseAffineStructure = baseOpenStructure (K := K)
    rw [Category.assoc,base_open_structure_comm,base_transition_structure_comm]

def baseStructure : Module51.gluedBaseLine (K := K) ⟶ Spec (CommRingCat.of K) :=
  colimit.desc (Module51.baseDiagram (K := K))
    (WidePushoutShape.mkCocone (F := Module51.baseDiagram (K := K))
      (baseOpenStructure (K := K)) (fun _ => baseAffineStructure)
      (base_structure_compatible (K := K)))

theorem baseStructure_on_chart (b : Bool) :
    Module51.baseChartImmersion (K := K) b ≫ baseStructure =
      baseAffineStructure (K := K) :=
  colimit.ι_desc (WidePushoutShape.mkCocone (F := Module51.baseDiagram (K := K))
    (baseOpenStructure (K := K)) (fun _ => baseAffineStructure)
    (base_structure_compatible (K := K))) (some b)

variable (P : K[X])

theorem affine_projection_structure :
    Module51.chartProjection P ≫ baseAffineStructure = Module52.chartStructure P := by
  change Spec.map (CommRingCat.ofHom (AdjoinRoot.of (Module48.chartEquation P))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K K[X])) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Module48.ChartRing P)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem curveStructure_factorization (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    Module51.globalProjection P g hd ≫ baseStructure =
      Module52.curveStructure P g hd := by
  apply (Module52.twoCurveOpenCover P g hd).hom_ext
  intro b
  change Bool at b
  change Module50.chartImmersion P g hd b ≫
    (Module51.globalProjection P g hd ≫ baseStructure) =
      Module50.chartImmersion P g hd b ≫ Module52.curveStructure P g hd
  rw [← Category.assoc,Module51.projectionOnChart_comm,Category.assoc,
    baseStructure_on_chart,Module52.curveStructure_on_chart]
  cases b
  · exact affine_projection_structure P
  · exact affine_projection_structure P.reverse

/-- The remaining geometric properness obligation is on the base
line alone; the cover is already finite and hence proper. -/
theorem curveStructure_proper_of_base (g : ℕ) (hd : P.natDegree = 2*(g+1))
    (hb : IsProper (baseStructure (K := K))) :
    IsProper (Module52.curveStructure P g hd) := by
  rw [← curveStructure_factorization P g hd]
  letI : IsProper (baseStructure (K := K)) := hb
  letI : IsProper (Module51.globalProjection P g hd) :=
    Module51.globalProjection_proper P g hd
  infer_instance

end
end PaperIIClean.Module53

#print axioms PaperIIClean.Module53.baseStructure
#print axioms PaperIIClean.Module53.curveStructure_factorization
#print axioms PaperIIClean.Module53.curveStructure_proper_of_base


/-! Module 53 continued: valuative existence on the glued base.
The two affine coordinates are reciprocal, so over any valuation ring
one of the two chart coordinates can be extended integrally. -/
namespace PaperIIClean.Module53
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K]

/-- A fraction-field point has an integral coordinate in at least one
of the two projective-line charts. -/
theorem integral_or_reciprocal {R L : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L] (x : L) :
    (∃ a : R, algebraMap R L a = x) ∨
      (x ≠ 0 ∧ ∃ a : R, algebraMap R L a = x⁻¹) := by
  let v := ValuationRing.valuation R L
  by_cases h : v x ≤ 1
  · left
    apply (ValuationRing.mem_integer_iff R L x).mp
    exact (Valuation.mem_integer_iff _ _).mpr h
  · right
    have hx : x ≠ 0 := by
      intro he
      apply h
      simp [he]
    refine ⟨hx,(ValuationRing.mem_integer_iff R L x⁻¹).mp ?_⟩
    apply (Valuation.mem_integer_iff _ _).mpr
    exact (v.one_le_val_iff hx).mp (le_of_lt (lt_of_not_ge h))

def basePoint {R : Type u} [CommRing R] (k : K →+* R) (x : R) (b : Bool) :
    Spec (CommRingCat.of R) ⟶ Module51.gluedBaseLine (K := K) :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom k x)) ≫ Module51.baseChartImmersion b

set_option backward.isDefEq.respectTransparency false in
/-- Points on the two charts with nonzero reciprocal coordinates
are identified in the actual gluing. -/
theorem basePoint_switch {L : Type u} [Field L] (k : K →+* L) (x : L) (hx : x ≠ 0) :
    basePoint k x false = basePoint k x⁻¹ true := by
  let f := eval₂RingHom k x
  let j := algebraMap K[X] (Module51.BaseOverlap K)
  have hu : IsUnit (f X) := by simpa [f] using isUnit_iff_ne_zero.mpr hx
  let ψ : Module51.BaseOverlap K →+* L := Localization.awayLift f X hu
  have hψ : ψ.comp j = f := by
    apply RingHom.ext
    intro a
    exact IsLocalization.Away.lift_eq (S := Module51.BaseOverlap K) X (g := f) hu a
  have hconst (a : K) : ψ (Module51.baseConstants a) = k a := by
    have h := DFunLike.congr_fun hψ (C a)
    simpa [Module51.baseConstants,j,f] using h
  have hZ : ψ (Module51.baseZ (K := K)) = x := by
    have h := DFunLike.congr_fun hψ (X : K[X])
    simpa [Module51.baseZ,j,f] using h
  have hI : ψ (Module51.baseInvZ (K := K)) = x⁻¹ := by
    have h := congrArg ψ (Module51.base_mul_inv (K := K))
    rw [map_mul,map_one,hZ] at h
    calc
      ψ (Module51.baseInvZ (K := K)) = x⁻¹ * (x * ψ (Module51.baseInvZ (K := K))) := by
        rw [← mul_assoc,inv_mul_cancel₀ hx,one_mul]
      _ = x⁻¹ := by rw [h,mul_one]
  have hψ' : (ψ.comp (Module51.baseReciprocal (K := K))).comp j =
      eval₂RingHom k x⁻¹ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change ψ (Module51.baseReciprocal (K := K) (Module51.baseConstants a)) = k a
      rw [Module51.baseReciprocal_constants,hconst]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change ψ (Module51.baseReciprocal (K := K) (Module51.baseZ (K := K))) = x⁻¹
      rw [Module51.baseReciprocal_Z,hI]
  let l := Spec.map (CommRingCat.ofHom ψ)
  have hfalse : l ≫ Module51.baseOpenInclusion (K := K) =
      Spec.map (CommRingCat.ofHom f) := by
    change Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom j) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hψ]
  have htrue : (l ≫ Module51.baseTransition (K := K)) ≫
      Module51.baseOpenInclusion (K := K) =
        Spec.map (CommRingCat.ofHom (eval₂RingHom k x⁻¹)) := by
    change (Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom (Module51.baseReciprocal (K := K)))) ≫
      Spec.map (CommRingCat.ofHom j) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,
      ← Spec.map_comp,← CommRingCat.ofHom_comp,hψ']
  unfold basePoint
  change Spec.map (CommRingCat.ofHom f) ≫ Module51.baseChartImmersion false =
    Spec.map (CommRingCat.ofHom (eval₂RingHom k x⁻¹)) ≫ Module51.baseChartImmersion true
  rw [← hfalse,← htrue]
  simp only [Category.assoc]
  exact congrArg (fun t : Module51.baseOpenScheme (K := K) ⟶
    Module51.gluedBaseLine => l ≫ t) (Module51.base_gluing_condition (K := K))

end
end PaperIIClean.Module53

#print axioms PaperIIClean.Module53.integral_or_reciprocal
#print axioms PaperIIClean.Module53.basePoint_switch


/-! Module 53 continued: explicit integral lifts of chart points,
with the required commutativity over the ground field. -/
namespace PaperIIClean.Module53
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K]

set_option backward.isDefEq.respectTransparency false in
theorem basePoint_structure {R : Type u} [CommRing R]
    (k : K →+* R) (x : R) (b : Bool) :
    basePoint k x b ≫ baseStructure = Spec.map (CommRingCat.ofHom k) := by
  unfold basePoint
  rw [Category.assoc,baseStructure_on_chart]
  change Spec.map (CommRingCat.ofHom (eval₂RingHom k x)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K K[X])) = _
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change eval₂ k x (C a) = k a
  simp

set_option backward.isDefEq.respectTransparency false in
theorem basePoint_changeRing {R S : Type u} [CommRing R] [CommRing S]
    (k : K →+* R) (j : R →+* S) (x : R) (b : Bool) :
    Spec.map (CommRingCat.ofHom j) ≫ basePoint k x b =
      basePoint (j.comp k) (j x) b := by
  unfold basePoint
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : j.comp (eval₂RingHom k x) = eval₂RingHom (j.comp k) (j x) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp
  rw [h]

/-- The generic point given in either affine chart extends over a
valuation ring, by changing to the reciprocal chart when necessary. -/
theorem basePoint_valuative_lift {R L : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    (k : K →+* R) (x : L) (b : Bool) :
    ∃ l : Spec (CommRingCat.of R) ⟶ Module51.gluedBaseLine (K := K),
      Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ l =
        basePoint ((algebraMap R L).comp k) x b ∧
      l ≫ baseStructure = Spec.map (CommRingCat.ofHom k) := by
  obtain ⟨a,ha⟩ | ⟨hx,a,ha⟩ := integral_or_reciprocal (R := R) x
  · refine ⟨basePoint k a b,?_,basePoint_structure k a b⟩
    rw [basePoint_changeRing,ha]
  · cases b
    · refine ⟨basePoint k a true,?_,basePoint_structure k a true⟩
      rw [basePoint_changeRing,ha]
      exact (basePoint_switch ((algebraMap R L).comp k) x hx).symm
    · refine ⟨basePoint k a false,?_,basePoint_structure k a false⟩
      rw [basePoint_changeRing,ha]
      simpa only [inv_inv] using
        basePoint_switch ((algebraMap R L).comp k) x⁻¹ (inv_ne_zero hx)

end
end PaperIIClean.Module53

#print axioms PaperIIClean.Module53.basePoint_structure
#print axioms PaperIIClean.Module53.basePoint_changeRing
#print axioms PaperIIClean.Module53.basePoint_valuative_lift


/-! Module 53 continued: any morphism from a local spectrum is
represented by a chart coordinate; this gives the full existence
part of Mathlib's valuative criterion, not merely a pointwise
statement. -/
namespace PaperIIClean.Module53
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K]

set_option backward.isDefEq.respectTransparency false in
theorem localSpectrum_chart_point {R : Type u} [CommRing R] [IsLocalRing R]
    (f : Spec (CommRingCat.of R) ⟶ Module51.gluedBaseLine (K := K)) :
    ∃ (b : Bool) (k : K →+* R) (x : R), f = basePoint k x b := by
  obtain ⟨b,y,hy⟩ := Module51.base_charts_cover
    (f (IsLocalRing.closedPoint R))
  letI : IsOpenImmersion (Module51.baseChartImmersion (K := K) b) :=
    Module51.baseChartImmersion_open b
  have h : Set.range f ⊆ (Module51.baseChartImmersion (K := K) b).opensRange := by
    rintro _ ⟨z,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map f.continuous).mem_open
      (Module51.baseChartImmersion (K := K) b).opensRange.is_open' ⟨y,hy⟩
  let l : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K[X]) :=
    IsOpenImmersion.lift (Module51.baseChartImmersion (K := K) b) f h
  let j : K[X] →+* R := (Spec.preimage l).hom
  let k : K →+* R := j.comp C
  have hj : j = eval₂RingHom k (j X) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [k]
    · simp
  refine ⟨b,k,j X,?_⟩
  have hl : l ≫ Module51.baseChartImmersion (K := K) b = f :=
    IsOpenImmersion.lift_fac _ _ h
  rw [← hl]
  unfold basePoint
  have hmap : Spec.map (CommRingCat.ofHom j) = l := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage l).hom) = l
    rw [CommRingCat.ofHom_hom,Spec.map_preimage]
  calc
    l ≫ Module51.baseChartImmersion (K := K) b =
        Spec.map (CommRingCat.ofHom j) ≫ Module51.baseChartImmersion b :=
      congrArg (fun m => m ≫ Module51.baseChartImmersion (K := K) b) hmap.symm
    _ = Spec.map (CommRingCat.ofHom (eval₂RingHom k (j X))) ≫
        Module51.baseChartImmersion b :=
      congrArg (fun m : K[X] →+* R =>
        Spec.map (CommRingCat.ofHom m) ≫ Module51.baseChartImmersion (K := K) b) hj

set_option backward.isDefEq.respectTransparency false in
theorem base_valuative_existence :
    ValuativeCriterion.Existence (baseStructure (K := K)) := by
  rintro ⟨R,L,i₁,i₂,w⟩
  obtain ⟨b,k,x,hx⟩ := localSpectrum_chart_point i₁
  let k₀ : K →+* R := (Spec.preimage i₂).hom
  have hi₂ : Spec.map (CommRingCat.ofHom k₀) = i₂ := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage i₂).hom) = i₂
    rw [CommRingCat.ofHom_hom,Spec.map_preimage]
  have hk : k = (algebraMap R L).comp k₀ := by
    have he : Spec.map (CommRingCat.ofHom k) =
        Spec.map (CommRingCat.ofHom ((algebraMap R L).comp k₀)) := by
      calc
        Spec.map (CommRingCat.ofHom k) = i₁ ≫ baseStructure := by
          rw [← basePoint_structure k x b,← hx]
        _ = Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ i₂ := w.w
        _ = Spec.map (CommRingCat.ofHom ((algebraMap R L).comp k₀)) := by
          rw [← hi₂,← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  obtain ⟨l,hl₁,hl₂⟩ := basePoint_valuative_lift k₀ x b
  refine ⟨⟨l,?_,?_⟩⟩
  · change Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ l = i₁
    exact hl₁.trans (by rw [← hk,← hx])
  · exact hl₂.trans hi₂

end
end PaperIIClean.Module53

#print axioms PaperIIClean.Module53.localSpectrum_chart_point
#print axioms PaperIIClean.Module53.base_valuative_existence


/-! Module 53 continued: the finiteness conditions required by the
valuative criterion. The base has two affine opens and their actual
intersection is the common affine localization. -/
namespace PaperIIClean.Module53
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K]

set_option backward.isDefEq.respectTransparency false in
theorem base_compactSpace : CompactSpace (Module51.gluedBaseLine (K := K)) := by
  constructor
  have h : (Set.univ : Set (Module51.gluedBaseLine (K := K))) =
      ⋃ b : Bool, Set.range (Module51.baseChartImmersion (K := K) b) := by
    ext x
    simp only [Set.mem_univ,Set.mem_iUnion,Set.mem_range,true_iff]
    exact Module51.base_charts_cover x
  rw [h]
  apply isCompact_iUnion
  intro b
  letI : CompactSpace ↥(Module51.baseCharts (K := K) b) := by
    change CompactSpace (PrimeSpectrum K[X])
    infer_instance
  exact isCompact_range (Module51.baseChartImmersion (K := K) b).continuous

set_option backward.isDefEq.respectTransparency false in
theorem base_quasiCompact : QuasiCompact (baseStructure (K := K)) := by
  letI : CompactSpace (Module51.gluedBaseLine (K := K)) := base_compactSpace
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem base_locallyOfFiniteType : LocallyOfFiniteType (baseStructure (K := K)) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
    (Module51.twoBaseOpenCover (K := K))]
  intro b
  change Bool at b
  change LocallyOfFiniteType (Module51.baseChartImmersion (K := K) b ≫ baseStructure)
  rw [baseStructure_on_chart]
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K[X])))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap K K[X]).FiniteType
  exact RingHom.finiteType_algebraMap.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem base_chart_intersection (b c : Bool) (hbc : b ≠ c) :
    Set.range (Module51.baseChartImmersion (K := K) b) ∩
      Set.range (Module51.baseChartImmersion (K := K) c) =
    Set.range (Module51.baseMaps (K := K) b ≫ Module51.baseChartImmersion b) := by
  have hcomm : Module51.baseMaps (K := K) b ≫ Module51.baseChartImmersion b =
      Module51.baseMaps (K := K) c ≫ Module51.baseChartImmersion c := by
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact Module51.base_gluing_condition
    · exact Module51.base_gluing_condition.symm
    · exact (hbc rfl).elim
  ext x
  constructor
  · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    obtain ⟨w,hw,_⟩ := Module51.base_cross_overlap hbc (hy.trans hz.symm)
    exact ⟨w,by rw [Scheme.Hom.comp_apply,hw,hy]⟩
  · rintro ⟨w,rfl⟩
    constructor
    · exact ⟨Module51.baseMaps (K := K) b w,rfl⟩
    · refine ⟨Module51.baseMaps (K := K) c w,?_⟩
      exact congrArg (fun j : Module51.baseOpenScheme (K := K) ⟶
        Module51.gluedBaseLine => j w) hcomm.symm

set_option backward.isDefEq.respectTransparency false in
theorem base_quasiSeparated : QuasiSeparated (baseStructure (K := K)) := by
  let U (b : Bool) := (Module51.baseChartImmersion (K := K) b).opensRange
  have hcover : TopologicalSpace.IsOpenCover U :=
    (Module51.twoBaseOpenCover (K := K)).isOpenCover_opensRange
  have ha (b : Bool) : IsAffineOpen (U b) := by
    letI : IsAffine (Module51.baseCharts (K := K) b) := by
      change IsAffine (Spec (CommRingCat.of K[X]))
      infer_instance
    exact isAffineOpen_opensRange _
  have hqs : QuasiSeparatedSpace (Module51.gluedBaseLine (K := K)) := by
    apply Scheme.quasiSeparatedSpace_of_isOpenCover U hcover ha
    intro b c
    by_cases hbc : b = c
    · subst c
      simpa using (ha b).isCompact
    · change IsCompact (Set.range (Module51.baseChartImmersion (K := K) b) ∩
        Set.range (Module51.baseChartImmersion (K := K) c))
      rw [base_chart_intersection b c hbc]
      letI : CompactSpace ↥(Module51.baseOpenScheme (K := K)) := by
        change CompactSpace (PrimeSpectrum (Module51.BaseOverlap K))
        infer_instance
      exact isCompact_range
        (Module51.baseMaps (K := K) b ≫ Module51.baseChartImmersion b).continuous
  letI := hqs
  infer_instance

/-- The only remaining valuative condition is uniqueness. -/
theorem base_proper_of_valuative_uniqueness
    (hu : ValuativeCriterion.Uniqueness (baseStructure (K := K))) :
    IsProper (baseStructure (K := K)) := by
  letI : QuasiCompact (baseStructure (K := K)) := base_quasiCompact
  letI : QuasiSeparated (baseStructure (K := K)) := base_quasiSeparated
  letI : LocallyOfFiniteType (baseStructure (K := K)) := base_locallyOfFiniteType
  exact IsProper.of_valuativeCriterion _ (ValuativeCriterion.iff.mpr
    ⟨base_valuative_existence,hu⟩)

end
end PaperIIClean.Module53

#print axioms PaperIIClean.Module53.base_quasiCompact
#print axioms PaperIIClean.Module53.base_locallyOfFiniteType
#print axioms PaperIIClean.Module53.base_quasiSeparated
#print axioms PaperIIClean.Module53.base_proper_of_valuative_uniqueness


/-! Module 53 continued: uniqueness of valuative lifts. Coordinates
agree in the same chart by monicity, and in opposite charts they
are mutual inverses. The inverse relation descends through the
injective fraction-field embedding. -/
namespace PaperIIClean.Module53
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K]

set_option backward.isDefEq.respectTransparency false in
theorem basePoint_switch_unit {L : Type u} [CommRing L] (k : K →+* L) (x y : L) (hxy : x*y = 1) :
    basePoint k x false = basePoint k y true := by
  let f := eval₂RingHom k x
  let j := algebraMap K[X] (Module51.BaseOverlap K)
  have hu : IsUnit (f X) := by
    simpa [f] using isUnit_iff_exists_inv.mpr ⟨y,hxy⟩
  let ψ : Module51.BaseOverlap K →+* L := Localization.awayLift f X hu
  have hψ : ψ.comp j = f := by
    apply RingHom.ext
    intro a
    exact IsLocalization.Away.lift_eq (S := Module51.BaseOverlap K) X (g := f) hu a
  have hconst (a : K) : ψ (Module51.baseConstants a) = k a := by
    have h := DFunLike.congr_fun hψ (C a)
    simpa [Module51.baseConstants,j,f] using h
  have hZ : ψ (Module51.baseZ (K := K)) = x := by
    have h := DFunLike.congr_fun hψ (X : K[X])
    simpa [Module51.baseZ,j,f] using h
  have hI : ψ (Module51.baseInvZ (K := K)) = y := by
    have h := congrArg ψ (Module51.base_mul_inv (K := K))
    rw [map_mul,map_one,hZ] at h
    calc
      ψ (Module51.baseInvZ (K := K)) = y * (x * ψ (Module51.baseInvZ (K := K))) := by
        rw [← mul_assoc, mul_comm y x,hxy,one_mul]
      _ = y := by rw [h,mul_one]
  have hψ' : (ψ.comp (Module51.baseReciprocal (K := K))).comp j =
      eval₂RingHom k y := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change ψ (Module51.baseReciprocal (K := K) (Module51.baseConstants a)) = k a
      rw [Module51.baseReciprocal_constants,hconst]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change ψ (Module51.baseReciprocal (K := K) (Module51.baseZ (K := K))) = y
      rw [Module51.baseReciprocal_Z,hI]
  let l := Spec.map (CommRingCat.ofHom ψ)
  have hfalse : l ≫ Module51.baseOpenInclusion (K := K) =
      Spec.map (CommRingCat.ofHom f) := by
    change Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom j) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hψ]
  have htrue : (l ≫ Module51.baseTransition (K := K)) ≫
      Module51.baseOpenInclusion (K := K) =
        Spec.map (CommRingCat.ofHom (eval₂RingHom k y)) := by
    change (Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom (Module51.baseReciprocal (K := K)))) ≫
      Spec.map (CommRingCat.ofHom j) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,
      ← Spec.map_comp,← CommRingCat.ofHom_comp,hψ']
  unfold basePoint
  change Spec.map (CommRingCat.ofHom f) ≫ Module51.baseChartImmersion false =
    Spec.map (CommRingCat.ofHom (eval₂RingHom k y)) ≫ Module51.baseChartImmersion true
  rw [← hfalse,← htrue]
  simp only [Category.assoc]
  exact congrArg (fun t : Module51.baseOpenScheme (K := K) ⟶
    Module51.gluedBaseLine => l ≫ t) (Module51.base_gluing_condition (K := K))


set_option backward.isDefEq.respectTransparency false in
theorem basePoint_same_chart {R : Type u} [CommRing R]
    (k k' : K →+* R) (x y : R) (b : Bool)
    (h : basePoint k x b = basePoint k' y b) : x = y := by
  letI : IsOpenImmersion (Module51.baseChartImmersion (K := K) b) :=
    Module51.baseChartImmersion_open b
  unfold basePoint at h
  have he : Spec.map (CommRingCat.ofHom (eval₂RingHom k x)) =
      Spec.map (CommRingCat.ofHom (eval₂RingHom k' y)) :=
    (cancel_mono (Module51.baseChartImmersion (K := K) b)).mp h
  have hr := Spec.map_injective he
  have hz := congrArg (fun j : CommRingCat.of K[X] ⟶ CommRingCat.of R => j.hom X) hr
  simpa using hz

set_option backward.isDefEq.respectTransparency false in
theorem basePoint_cross_nonzero {L : Type u} [Field L]
    (k : K →+* L) (x y : L)
    (h : basePoint k x false = basePoint k y true) : x ≠ 0 := by
  let p := IsLocalRing.closedPoint L
  let a := Spec.map (CommRingCat.ofHom (eval₂RingHom k x)) p
  let b := Spec.map (CommRingCat.ofHom (eval₂RingHom k y)) p
  have he : Module51.baseChartImmersion (K := K) false a =
      Module51.baseChartImmersion (K := K) true b :=
    congrArg (fun j : Spec (CommRingCat.of L) ⟶ Module51.gluedBaseLine (K := K) => j p) h
  obtain ⟨z,hz,_⟩ := Module51.base_cross_overlap (by decide : false ≠ true) he
  have hm : a ∈ (Module51.baseMaps (K := K) false).opensRange := ⟨z,hz⟩
  rw [Module51.baseMaps_range] at hm
  intro hx
  apply hm
  change (eval₂RingHom k x) X ∈ p.asIdeal
  simp [hx]

set_option backward.isDefEq.respectTransparency false in
theorem basePoint_cross_product {L : Type u} [Field L]
    (k : K →+* L) (x y : L)
    (h : basePoint k x false = basePoint k y true) : x*y = 1 := by
  have hx := basePoint_cross_nonzero k x y h
  have he := basePoint_same_chart k k x⁻¹ y true
    ((basePoint_switch k x hx).symm.trans h)
  rw [← he,mul_inv_cancel₀ hx]

set_option backward.isDefEq.respectTransparency false in
theorem basePoint_fraction_injective {R L : Type u} [CommRing R] [IsDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (k : K →+* R) (x y : R) (b c : Bool)
    (h : Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ basePoint k x b =
      Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ basePoint k y c) :
    basePoint k x b = basePoint k y c := by
  rw [basePoint_changeRing,basePoint_changeRing] at h
  let j := algebraMap R L
  have hj : Function.Injective j := IsFractionRing.injective R L
  by_cases hbc : b = c
  · subst c
    have he := basePoint_same_chart (j.comp k) (j.comp k) (j x) (j y) b h
    rw [hj he]
  · cases b <;> cases c
    · exact (hbc rfl).elim
    · have hp := basePoint_cross_product (j.comp k) (j x) (j y) h
      have hxy : x*y = 1 := hj (by simpa only [map_mul,map_one] using hp)
      exact basePoint_switch_unit k x y hxy
    · have hp := basePoint_cross_product (j.comp k) (j y) (j x) h.symm
      have hyx : y*x = 1 := hj (by simpa only [map_mul,map_one] using hp)
      exact (basePoint_switch_unit k y x hyx).symm
    · exact (hbc rfl).elim

set_option backward.isDefEq.respectTransparency false in
theorem base_valuative_uniqueness :
    ValuativeCriterion.Uniqueness (baseStructure (K := K)) := by
  intro S
  constructor
  rintro ⟨l₁,h₁,h₁'⟩ ⟨l₂,h₂,h₂'⟩
  ext : 1
  obtain ⟨b,k,x,hx⟩ := localSpectrum_chart_point l₁
  obtain ⟨c,k',y,hy⟩ := localSpectrum_chart_point l₂
  have hk : k = k' := by
    have he : Spec.map (CommRingCat.ofHom k) = Spec.map (CommRingCat.ofHom k') := by
      rw [← basePoint_structure k x b,← basePoint_structure k' y c,← hx,← hy,h₁',h₂']
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  subst k'
  change l₁ = l₂
  rw [hx,hy]
  apply basePoint_fraction_injective (L := S.K)
  rw [← hx,← hy,h₁,h₂]

theorem base_proper : IsProper (baseStructure (K := K)) :=
  base_proper_of_valuative_uniqueness base_valuative_uniqueness

theorem curveStructure_proper (P : K[X]) (g : ℕ) (hd : P.natDegree = 2*(g+1)) :
    IsProper (Module52.curveStructure P g hd) :=
  curveStructure_proper_of_base P g hd base_proper

end
end PaperIIClean.Module53

#print axioms PaperIIClean.Module53.basePoint_fraction_injective
#print axioms PaperIIClean.Module53.base_valuative_uniqueness
#print axioms PaperIIClean.Module53.base_proper
#print axioms PaperIIClean.Module53.curveStructure_proper


/-! Module 53 continued: the Laurent-coefficient calculation for the
odd summand in the two-chart Cech complex. This is a linear-algebra
calculation, not yet an identification with scheme sheaf cohomology.
The surviving exponents are -1,...,-g. -/
namespace PaperIIClean.Module53.GenusCoefficients
noncomputable section
universe u
variable (K : Type u) [Field K]

def middleExponent (g : ℕ) : Fin g ↪ ℤ where
  toFun i := -((i.val : ℤ) + 1)
  inj' := by
    intro i j h
    apply Fin.ext
    change -((i.val : ℤ) + 1) = -((j.val : ℤ) + 1) at h
    omega

def middleCoefficients (g : ℕ) : (ℤ →₀ K) →ₗ[K] (Fin g → K) where
  toFun f i := f (middleExponent g i)
  map_add' f h := by ext i; simp
  map_smul' a f := by ext i; simp

theorem middleCoefficients_surjective (g : ℕ) :
    Function.Surjective (middleCoefficients K g) := by
  intro f
  refine ⟨Finsupp.embDomain (middleExponent g) (Finsupp.equivFunOnFinite.symm f),?_⟩
  ext i
  change Finsupp.embDomain (middleExponent g) (Finsupp.equivFunOnFinite.symm f)
    (middleExponent g i) = f i
  rw [Finsupp.embDomain_apply_self]
  rfl

/-- The exponents supplied by the finite chart and the reversed
chart are exactly the complement of the middle interval. -/
theorem middle_kernel_iff (g : ℕ) (f : ℤ →₀ K) :
    f ∈ LinearMap.ker (middleCoefficients K g) ↔
      ∃ a b : ℤ →₀ K, f = a+b ∧
        (∀ n : ℤ, n < 0 → a n = 0) ∧
        (∀ n : ℤ, -(g : ℤ)-1 < n → b n = 0) := by
  classical
  constructor
  · intro h
    have hz (i : Fin g) : f (middleExponent g i) = 0 :=
      congrFun (LinearMap.mem_ker.mp h) i
    refine ⟨f.filter (fun n => 0 ≤ n),f.filter (fun n => n ≤ -(g : ℤ)-1),?_,?_,?_⟩
    · ext n
      simp only [Finsupp.add_apply,Finsupp.filter_apply]
      by_cases hn : 0 ≤ n
      · have hnot : ¬ n ≤ -(g : ℤ)-1 := by omega
        simp [hn,hnot]
      · by_cases hl : n ≤ -(g : ℤ)-1
        · simp [hn,hl]
        · let i : Fin g := ⟨(-n-1).toNat,by omega⟩
          have hi : middleExponent g i = n := by
            change -(((-n-1).toNat : ℤ) + 1) = n
            omega
          have hzero := hz i
          rw [hi] at hzero
          simp [hn,hl,hzero]
    · intro n hn
      rw [Finsupp.filter_apply, if_neg (show ¬ 0 ≤ n from by omega)]
    · intro n hn
      rw [Finsupp.filter_apply, if_neg (show ¬ n ≤ -(g : ℤ)-1 from by omega)]
  · rintro ⟨a,b,rfl,ha,hb⟩
    apply LinearMap.mem_ker.mpr
    ext i
    change a (middleExponent g i) + b (middleExponent g i) = 0
    have hneg : middleExponent g i < 0 := by
      change -((i.val : ℤ)+1) < 0
      omega
    have hbound : -(g : ℤ)-1 < middleExponent g i := by
      change -(g : ℤ)-1 < -((i.val : ℤ)+1)
      have hi := i.isLt
      omega
    rw [ha _ hneg,hb _ hbound,zero_add]

def middleQuotientEquiv (g : ℕ) :
    ((ℤ →₀ K) ⧸ LinearMap.ker (middleCoefficients K g)) ≃ₗ[K] (Fin g → K) :=
  (middleCoefficients K g).quotKerEquivOfSurjective (middleCoefficients_surjective K g)

theorem middleQuotient_finrank (g : ℕ) :
    Module.finrank K ((ℤ →₀ K) ⧸ LinearMap.ker (middleCoefficients K g)) = g := by
  rw [(middleQuotientEquiv K g).finrank_eq]
  simp

end
end PaperIIClean.Module53.GenusCoefficients

#print axioms PaperIIClean.Module53.GenusCoefficients.middle_kernel_iff
#print axioms PaperIIClean.Module53.GenusCoefficients.middleQuotient_finrank


/-! Module 53 continued: identification of the actual common open
with a quadratic algebra over Laurent polynomials. This is the
coordinate-ring comparison needed before computing its Cech complex. -/
namespace PaperIIClean.Module53.GenusOverlap
open Polynomial
noncomputable section
universe u
variable {K : Type u} [Field K]

def baseLaurentEquiv : Module51.BaseOverlap K ≃ₐ[K[X]] LaurentPolynomial K :=
  IsLocalization.algEquiv (Submonoid.powers (X : K[X])) _ _

theorem baseLaurent_Z :
    baseLaurentEquiv (K := K) (Module51.baseZ (K := K)) =
      LaurentPolynomial.T 1 := by
  unfold Module51.baseZ
  rw [AlgEquiv.commutes, LaurentPolynomial.algebraMap_eq_toLaurent,
    Polynomial.toLaurent_X]

theorem baseLaurent_constants (k : K) :
    baseLaurentEquiv (K := K) (Module51.baseConstants k) =
      LaurentPolynomial.C k := by
  change baseLaurentEquiv (K := K) (algebraMap K[X] (Module51.BaseOverlap K) (C k)) = _
  rw [AlgEquiv.commutes, LaurentPolynomial.algebraMap_eq_toLaurent,
    Polynomial.toLaurent_C]

theorem baseLaurent_inv :
    baseLaurentEquiv (K := K) (Module51.baseInvZ (K := K)) =
      LaurentPolynomial.T (-1) := by
  let e := baseLaurentEquiv (K := K)
  have h : LaurentPolynomial.T 1 * e (Module51.baseInvZ (K := K)) = 1 := by
    rw [← baseLaurent_Z, ← map_mul, Module51.base_mul_inv, map_one]
  have ht : (LaurentPolynomial.T (-1) : LaurentPolynomial K) *
      LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]
    norm_num [LaurentPolynomial.T_zero]
  calc
    e (Module51.baseInvZ (K := K)) =
        LaurentPolynomial.T (-1) *
          (LaurentPolynomial.T 1 * e (Module51.baseInvZ (K := K))) := by
      rw [← mul_assoc,ht,one_mul]
    _ = _ := by rw [h,mul_one]

variable (P : K[X])

def localizedEquation : (Module51.BaseOverlap K)[X] :=
  X^2 - C (algebraMap K[X] (Module51.BaseOverlap K) P)

abbrev LocalizedQuadratic := AdjoinRoot (localizedEquation P)

theorem localizedEquation_monic : (localizedEquation P).Monic :=
  monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)

theorem localizedEquation_degree : (localizedEquation P).natDegree = 2 := by
  letI : Nontrivial (Module51.BaseOverlap K) :=
    (baseLaurentEquiv (K := K)).symm.injective.nontrivial
  unfold localizedEquation
  exact natDegree_X_pow_sub_C

def localizedW : LocalizedQuadratic P := AdjoinRoot.root (localizedEquation P)

theorem localized_relation :
    (localizedW P)^2 =
      AdjoinRoot.of (localizedEquation P) (algebraMap K[X] (Module51.BaseOverlap K) P) := by
  have h := AdjoinRoot.eval₂_root (localizedEquation P)
  change (X^2 - C (algebraMap K[X] (Module51.BaseOverlap K) P) :
    (Module51.BaseOverlap K)[X]).eval₂
      (AdjoinRoot.of (localizedEquation P)) (localizedW P) = 0 at h
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] at h
  exact h

def localizedPowerBasis : PowerBasis (Module51.BaseOverlap K) (LocalizedQuadratic P) :=
  AdjoinRoot.powerBasis' (localizedEquation_monic P)

theorem localizedPowerBasis_dim : (localizedPowerBasis P).dim = 2 :=
  localizedEquation_degree P

def chartToLocalized : Module48.ChartRing P →+* LocalizedQuadratic P :=
  AdjoinRoot.lift ((AdjoinRoot.of (localizedEquation P)).comp
    (algebraMap K[X] (Module51.BaseOverlap K))) (localizedW P) (by
      simpa only [Module48.chartEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
        RingHom.comp_apply,sub_eq_zero] using localized_relation P)

theorem chartToLocalized_of (a : K[X]) :
    chartToLocalized P (AdjoinRoot.of (Module48.chartEquation P) a) =
      AdjoinRoot.of (localizedEquation P) (algebraMap K[X] (Module51.BaseOverlap K) a) := by
  simp [chartToLocalized]

theorem chartToLocalized_W :
    chartToLocalized P (Module48.chartW P) = localizedW P := by
  simp [chartToLocalized,Module48.chartW]

theorem chartToLocalized_Z :
    chartToLocalized P (Module48.chartZ P) =
      AdjoinRoot.of (localizedEquation P) (Module51.baseZ (K := K)) := by
  exact chartToLocalized_of P X

def overlapToLocalized : Module49.ChartOverlap P →+* LocalizedQuadratic P :=
  Localization.awayLift (chartToLocalized P) (Module48.chartZ P) (by
    rw [chartToLocalized_Z]
    exact isUnit_iff_exists_inv.mpr
      ⟨AdjoinRoot.of (localizedEquation P) (Module51.baseInvZ (K := K)), by
        rw [← map_mul,Module51.base_mul_inv,map_one]⟩)

theorem overlapToLocalized_W :
    overlapToLocalized P (Module49.overlapW P) = localizedW P := by
  unfold overlapToLocalized Module49.overlapW
  rw [IsLocalization.Away.lift_eq,chartToLocalized_W]

theorem overlapToLocalized_base :
    (overlapToLocalized P).comp (Module51.baseOverlapRingMap P) =
      AdjoinRoot.of (localizedEquation P) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
  apply RingHom.ext
  intro a
  change overlapToLocalized P
    (Module51.baseOverlapRingMap P (algebraMap K[X] (Module51.BaseOverlap K) a)) =
      AdjoinRoot.of (localizedEquation P) (algebraMap K[X] (Module51.BaseOverlap K) a)
  have h : Module51.baseOverlapRingMap P (algebraMap K[X] (Module51.BaseOverlap K) a) =
      Module51.baseChartRingMap P a := by
    unfold Module51.baseOverlapRingMap
    rw [IsLocalization.Away.lift_eq]
  rw [h]
  change overlapToLocalized P (algebraMap (Module48.ChartRing P) (Module49.ChartOverlap P)
    (AdjoinRoot.of (Module48.chartEquation P) a)) = _
  unfold overlapToLocalized
  rw [IsLocalization.Away.lift_eq,chartToLocalized_of]

theorem localizedToOverlap_relation :
    (Module49.overlapW P)^2 =
      Module51.baseOverlapRingMap P (algebraMap K[X] (Module51.BaseOverlap K) P) := by
  have h : Module51.baseOverlapRingMap P (algebraMap K[X] (Module51.BaseOverlap K) P) =
      Module51.baseChartRingMap P P := by
    unfold Module51.baseOverlapRingMap
    rw [IsLocalization.Away.lift_eq]
  rw [h]
  change (algebraMap (Module48.ChartRing P) (Module49.ChartOverlap P)
    (Module48.chartW P))^2 = algebraMap (Module48.ChartRing P) (Module49.ChartOverlap P)
      (AdjoinRoot.of (Module48.chartEquation P) P)
  rw [← map_pow,Module48.chart_relation]

def localizedToOverlap : LocalizedQuadratic P →+* Module49.ChartOverlap P :=
  AdjoinRoot.lift (Module51.baseOverlapRingMap P) (Module49.overlapW P) (by
    simpa only [localizedEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
      using localizedToOverlap_relation P)

theorem localizedToOverlap_of (a : Module51.BaseOverlap K) :
    localizedToOverlap P (AdjoinRoot.of (localizedEquation P) a) =
      Module51.baseOverlapRingMap P a := by
  simp [localizedToOverlap]

theorem localizedToOverlap_W :
    localizedToOverlap P (localizedW P) = Module49.overlapW P := by
  simp [localizedToOverlap,localizedW]

theorem localizedToOverlap_comp :
    (localizedToOverlap P).comp (overlapToLocalized P) =
      RingHom.id (Module49.ChartOverlap P) := by
  apply Module49.overlap_hom_ext P
  · intro a
    change localizedToOverlap P (overlapToLocalized P (Module49.overlapConstants P a)) = _
    rw [← Module51.baseOverlapRingMap_constants]
    have h := DFunLike.congr_fun (overlapToLocalized_base P) (Module51.baseConstants a)
    change overlapToLocalized P (Module51.baseOverlapRingMap P (Module51.baseConstants a)) = _ at h
    rw [h,localizedToOverlap_of]
    rfl
  · change localizedToOverlap P (overlapToLocalized P (Module49.overlapZ P)) = _
    rw [← Module51.baseOverlapRingMap_Z]
    have h := DFunLike.congr_fun (overlapToLocalized_base P) (Module51.baseZ (K := K))
    change overlapToLocalized P (Module51.baseOverlapRingMap P (Module51.baseZ (K := K))) = _ at h
    rw [h,localizedToOverlap_of]
    rfl
  · change localizedToOverlap P (overlapToLocalized P (Module49.overlapW P)) = _
    rw [overlapToLocalized_W,localizedToOverlap_W]
    rfl

theorem overlapToLocalized_comp :
    (overlapToLocalized P).comp (localizedToOverlap P) =
      RingHom.id (LocalizedQuadratic P) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change overlapToLocalized P (localizedToOverlap P (AdjoinRoot.of (localizedEquation P) a)) = _
    rw [localizedToOverlap_of]
    exact DFunLike.congr_fun (overlapToLocalized_base P) a
  · change overlapToLocalized P (localizedToOverlap P (localizedW P)) = localizedW P
    rw [localizedToOverlap_W,overlapToLocalized_W]

def overlapQuadraticEquiv : Module49.ChartOverlap P ≃+* LocalizedQuadratic P :=
  RingEquiv.ofRingHom (overlapToLocalized P) (localizedToOverlap P)
    (overlapToLocalized_comp P) (localizedToOverlap_comp P)

end
end PaperIIClean.Module53.GenusOverlap

#print axioms PaperIIClean.Module53.GenusOverlap.baseLaurentEquiv
#print axioms PaperIIClean.Module53.GenusOverlap.baseLaurent_inv
#print axioms PaperIIClean.Module53.GenusOverlap.localizedPowerBasis_dim
#print axioms PaperIIClean.Module53.GenusOverlap.overlapQuadraticEquiv


/-! Module 53: the actual even/odd coefficient decomposition on the
two affine charts and on their common open. The transition formula
is derived from the already constructed ring morphisms. -/
namespace PaperIIClean.Module53.GenusOverlap
open Polynomial Module
noncomputable section
universe u
variable {K : Type u} [Field K]

private def twoBasis {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (pb : PowerBasis R S) (hd : pb.dim = 2) : Basis (Fin 2) R S :=
  pb.basis.reindex (finCongr hd)

private theorem twoBasis_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (pb : PowerBasis R S) (hd : pb.dim = 2) :
    twoBasis pb hd 0 = 1 := by
  rw [twoBasis,Basis.reindex_apply,pb.basis_eq_pow]
  have h : ((finCongr hd).symm (0 : Fin 2)).val = 0 := rfl
  rw [h,pow_zero]

private theorem twoBasis_one {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (pb : PowerBasis R S) (hd : pb.dim = 2) :
    twoBasis pb hd 1 = pb.gen := by
  rw [twoBasis,Basis.reindex_apply,pb.basis_eq_pow]
  have h : ((finCongr hd).symm (1 : Fin 2)).val = 1 := rfl
  rw [h,pow_one]

private theorem quadratic_decompose {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (pb : PowerBasis R S) (hd : pb.dim = 2) (z : S) :
    ∃ a b : R, z = algebraMap R S a + algebraMap R S b * pb.gen := by
  let B := twoBasis pb hd
  have h := B.sum_repr z
  rw [Fin.sum_univ_two] at h
  refine ⟨B.repr z 0,B.repr z 1,?_⟩
  have h0 : B 0 = 1 := twoBasis_zero pb hd
  have h1 : B 1 = pb.gen := twoBasis_one pb hd
  simpa only [h0,h1,Algebra.smul_def,mul_one] using h.symm

private theorem quadratic_decompose_unique {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (pb : PowerBasis R S) (hd : pb.dim = 2)
    (a b c d : R)
    (h : algebraMap R S a + algebraMap R S b * pb.gen =
      algebraMap R S c + algebraMap R S d * pb.gen) : a = c ∧ b = d := by
  let B := twoBasis pb hd
  have he : a • B 0 + b • B 1 = c • B 0 + d • B 1 := by
    change a • twoBasis pb hd 0 + b • twoBasis pb hd 1 =
      c • twoBasis pb hd 0 + d • twoBasis pb hd 1
    simpa only [twoBasis_zero,twoBasis_one,Algebra.smul_def,mul_one] using h
  have h0 := congrArg (fun z : S => B.repr z 0) he
  have h1 := congrArg (fun z : S => B.repr z 1) he
  constructor
  · simpa using h0
  · simpa using h1

variable (P : K[X])

theorem chart_coefficient_decomposition (z : Module48.ChartRing P) :
    ∃ a b : K[X], z = AdjoinRoot.of (Module48.chartEquation P) a +
      AdjoinRoot.of (Module48.chartEquation P) b * Module48.chartW P := by
  exact quadratic_decompose (Module48.chartPowerBasis P)
    (Module48.chartPowerBasis_dim P) z

theorem chart_coefficient_unique (a b c d : K[X])
    (h : AdjoinRoot.of (Module48.chartEquation P) a +
      AdjoinRoot.of (Module48.chartEquation P) b * Module48.chartW P =
      AdjoinRoot.of (Module48.chartEquation P) c +
      AdjoinRoot.of (Module48.chartEquation P) d * Module48.chartW P) :
    a = c ∧ b = d := by
  exact quadratic_decompose_unique (Module48.chartPowerBasis P)
    (Module48.chartPowerBasis_dim P) a b c d h

theorem overlap_coefficient_decomposition (z : Module49.ChartOverlap P) :
    ∃ a b : Module51.BaseOverlap K, z = Module51.baseOverlapRingMap P a +
      Module51.baseOverlapRingMap P b * Module49.overlapW P := by
  obtain ⟨a,b,h⟩ := quadratic_decompose (localizedPowerBasis P)
    (localizedPowerBasis_dim P) (overlapToLocalized P z)
  change overlapToLocalized P z =
    AdjoinRoot.of (localizedEquation P) a +
      AdjoinRoot.of (localizedEquation P) b * localizedW P at h
  have he := DFunLike.congr_fun (localizedToOverlap_comp P) z
  change localizedToOverlap P (overlapToLocalized P z) = z at he
  refine ⟨a,b,?_⟩
  rw [← he,h,map_add,map_mul,localizedToOverlap_of,localizedToOverlap_of,
    localizedToOverlap_W]

theorem overlap_coefficient_unique (a b c d : Module51.BaseOverlap K)
    (h : Module51.baseOverlapRingMap P a +
      Module51.baseOverlapRingMap P b * Module49.overlapW P =
      Module51.baseOverlapRingMap P c +
      Module51.baseOverlapRingMap P d * Module49.overlapW P) : a = c ∧ b = d := by
  have he := congrArg (overlapToLocalized P) h
  have hbase (t : Module51.BaseOverlap K) :
      overlapToLocalized P (Module51.baseOverlapRingMap P t) =
        AdjoinRoot.of (localizedEquation P) t :=
    DFunLike.congr_fun (overlapToLocalized_base P) t
  simp only [map_add,map_mul,hbase,overlapToLocalized_W] at he
  exact quadratic_decompose_unique (localizedPowerBasis P)
    (localizedPowerBasis_dim P) a b c d he

theorem finite_restriction_coefficients (a b : K[X]) :
    algebraMap (Module48.ChartRing P) (Module49.ChartOverlap P)
      (AdjoinRoot.of (Module48.chartEquation P) a +
       AdjoinRoot.of (Module48.chartEquation P) b * Module48.chartW P) =
      Module51.baseOverlapRingMap P (algebraMap K[X] (Module51.BaseOverlap K) a) +
      Module51.baseOverlapRingMap P (algebraMap K[X] (Module51.BaseOverlap K) b) *
        Module49.overlapW P := by
  have h (t : K[X]) : Module51.baseOverlapRingMap P
      (algebraMap K[X] (Module51.BaseOverlap K) t) = Module51.baseChartRingMap P t := by
    unfold Module51.baseOverlapRingMap
    rw [IsLocalization.Away.lift_eq]
  rw [h,h,map_add,map_mul]
  rfl

theorem infinity_restriction_coefficients (g : ℕ) (hd : P.natDegree = 2*(g+1))
    (a b : K[X]) :
    Module49.infinityOverlapToFinite P g hd
      (algebraMap (Module48.ChartRing P.reverse) (Module49.ChartOverlap P.reverse)
        (AdjoinRoot.of (Module48.chartEquation P.reverse) a +
         AdjoinRoot.of (Module48.chartEquation P.reverse) b * Module48.chartW P.reverse)) =
      Module51.baseOverlapRingMap P (Module51.baseReciprocal
        (algebraMap K[X] (Module51.BaseOverlap K) a)) +
      Module51.baseOverlapRingMap P (Module51.baseReciprocal
        (algebraMap K[X] (Module51.BaseOverlap K) b) *
        (Module51.baseInvZ (K := K))^(g+1)) * Module49.overlapW P := by
  rw [finite_restriction_coefficients,map_add,map_mul,Module49.forward_overlap_W]
  have h (t : Module51.BaseOverlap K) :
      Module49.infinityOverlapToFinite P g hd (Module51.baseOverlapRingMap P.reverse t) =
        Module51.baseOverlapRingMap P (Module51.baseReciprocal t) :=
    DFunLike.congr_fun (Module51.overlap_projection_compatibility P g hd) t
  rw [h,h,map_mul,map_pow,Module51.baseOverlapRingMap_inv]
  ring

end
end PaperIIClean.Module53.GenusOverlap

#print axioms PaperIIClean.Module53.GenusOverlap.chart_coefficient_decomposition
#print axioms PaperIIClean.Module53.GenusOverlap.overlap_coefficient_unique
#print axioms PaperIIClean.Module53.GenusOverlap.finite_restriction_coefficients
#print axioms PaperIIClean.Module53.GenusOverlap.infinity_restriction_coefficients


/-! The dimension calculation in manuscript Lemma Y-rankone.
This proves the linear algebra consequence of the Raynaud dimension
and coefficient-field action. It does not construct the Raynaud
quotient or assume the truth of a modularity statement. -/
namespace PaperIIClean.Module53.RaynaudDimension
universe u v w
variable (F : Type u) (E : Type v) (Y : Type w)
  [Field F] [Field E] [Algebra F E] [AddCommGroup Y]
  [Module F Y] [Module E Y] [IsScalarTower F E Y]

theorem period_rank_one_of_dimensions
    (hd : 0 < Module.finrank F E)
    (hy : Module.finrank F Y = Module.finrank F E) :
    Module.finrank E Y = 1 := by
  have h := Module.finrank_mul_finrank F E Y
  rw [hy] at h
  have h' : Module.finrank F E * Module.finrank E Y =
      Module.finrank F E * 1 := by simpa only [mul_one] using h
  exact Nat.eq_of_mul_eq_mul_left hd h'

end PaperIIClean.Module53.RaynaudDimension

#print axioms PaperIIClean.Module53.RaynaudDimension.period_rank_one_of_dimensions

/-! Module 71: the actual two-chart additive Cech differential.
The source rings and overlap are those of the constructed curve,
not arbitrary vector spaces. The comparison with derived sheaf
cohomology (Module 72) is a separate obligation. -/
namespace PaperIIClean.Module71
open Polynomial
noncomputable section
universe u
variable {K : Type u} [Field K] (P : K[X]) (g : ℕ)
    (hd : P.natDegree = 2*(g+1))

def finiteRestriction : Module48.ChartRing P →+* Module49.ChartOverlap P :=
  algebraMap _ _

def infinityRestriction : Module48.ChartRing P.reverse →+* Module49.ChartOverlap P :=
  (Module49.infinityOverlapToFinite P g hd).comp (algebraMap _ _)

def differential :
    (Module48.ChartRing P × Module48.ChartRing P.reverse) →+ Module49.ChartOverlap P where
  toFun x := finiteRestriction P x.1 - infinityRestriction P g hd x.2
  map_zero' := by simp
  map_add' x y := by
    change finiteRestriction P (x.1+y.1) - infinityRestriction P g hd (x.2+y.2) =
      (finiteRestriction P x.1 - infinityRestriction P g hd x.2) +
      (finiteRestriction P y.1 - infinityRestriction P g hd y.2)
    rw [map_add,map_add]
    abel

/-- The degree-one additive Cech cokernel for the chosen cover. -/
abbrev CechOne := Module49.ChartOverlap P ⧸ (differential P g hd).range

/-- The degree-zero cocycles are precisely pairs of agreeing sections. -/
theorem cocycle_iff (x : Module48.ChartRing P × Module48.ChartRing P.reverse) :
    x ∈ (differential P g hd).ker ↔
      finiteRestriction P x.1 = infinityRestriction P g hd x.2 := by
  change finiteRestriction P x.1 - infinityRestriction P g hd x.2 = 0 ↔ _
  exact sub_eq_zero

def chartPair (a b : K[X]) : Module48.ChartRing P :=
  AdjoinRoot.of (Module48.chartEquation P) a +
    AdjoinRoot.of (Module48.chartEquation P) b * Module48.chartW P

def baseLift (a : K[X]) : Module51.BaseOverlap K :=
  algebraMap K[X] (Module51.BaseOverlap K) a

def reciprocalLift (a : K[X]) : Module51.BaseOverlap K :=
  Module51.baseReciprocal (baseLift a)

def overlapPair (a b : Module51.BaseOverlap K) : Module49.ChartOverlap P :=
  Module51.baseOverlapRingMap P a +
    Module51.baseOverlapRingMap P b * Module49.overlapW P

/-- The actual differential in the unique even/odd coordinates. -/
theorem differential_coordinates (a b c d : K[X]) :
    differential P g hd (chartPair P a b,chartPair P.reverse c d) =
      overlapPair P (baseLift a - reciprocalLift c)
        (baseLift b - reciprocalLift d * (Module51.baseInvZ (K := K))^(g+1)) := by
  change algebraMap (Module48.ChartRing P) (Module49.ChartOverlap P) (chartPair P a b) -
    Module49.infinityOverlapToFinite P g hd
      (algebraMap (Module48.ChartRing P.reverse) (Module49.ChartOverlap P.reverse)
        (chartPair P.reverse c d)) = _
  unfold chartPair overlapPair baseLift reciprocalLift
  rw [Module53.GenusOverlap.finite_restriction_coefficients,
    Module53.GenusOverlap.infinity_restriction_coefficients P g hd,map_sub,map_sub]
  simp only [baseLift, map_mul, map_pow]
  <;> ring

/-- Exact characterization of the image of the actual differential.
This reduces the Cech quotient calculation to the two Laurent bands. -/
theorem range_coordinates (a b : Module51.BaseOverlap K) :
    overlapPair P a b ∈ (differential P g hd).range ↔
      ∃ x y z w : K[X], a = baseLift x - reciprocalLift z ∧
        b = baseLift y - reciprocalLift w * (Module51.baseInvZ (K := K))^(g+1) := by
  constructor
  · rintro ⟨⟨s,t⟩,hst⟩
    obtain ⟨x,y,hxy⟩ := Module53.GenusOverlap.chart_coefficient_decomposition P s
    obtain ⟨z,w,hzw⟩ := Module53.GenusOverlap.chart_coefficient_decomposition P.reverse t
    change s = chartPair P x y at hxy
    change t = chartPair P.reverse z w at hzw
    rw [hxy,hzw,differential_coordinates] at hst
    have h := Module53.GenusOverlap.overlap_coefficient_unique P _ _ _ _ hst.symm
    exact ⟨x,y,z,w,h.1,h.2⟩
  · rintro ⟨x,y,z,w,ha,hb⟩
    refine ⟨(chartPair P x y,chartPair P.reverse z w),?_⟩
    rw [differential_coordinates,← ha,← hb]

theorem cech_class_zero_iff (a b : Module51.BaseOverlap K) :
    (overlapPair P a b : CechOne P g hd) = 0 ↔
      ∃ x y z w : K[X], a = baseLift x - reciprocalLift z ∧
        b = baseLift y - reciprocalLift w * (Module51.baseInvZ (K := K))^(g+1) := by
  rw [QuotientAddGroup.eq_zero_iff,range_coordinates]

end
end PaperIIClean.Module71
#print axioms PaperIIClean.Module71.differential
#print axioms PaperIIClean.Module71.differential_coordinates
#print axioms PaperIIClean.Module71.range_coordinates
#print axioms PaperIIClean.Module71.cech_class_zero_iff


/-! Module 73: Laurent-band calculation in the actual Laurent ring.
The comparison of the overlap ring with these Laurent coefficients and
the derived sheaf-cohomology identification are separate steps. -/
namespace PaperIIClean.Module73
open Polynomial LaurentPolynomial
noncomputable section
universe u
variable {K : Type u} [Field K]

theorem polynomial_negative_coeff (a : K[X]) (n : ℤ) (hn : n < 0) :
    a.toLaurent.coeff n = 0 := by
  classical
  by_contra he
  have hm := Finsupp.mem_support_iff.mpr he
  rw [LaurentPolynomial.support_coeff_toLaurent] at hm
  obtain ⟨i,hi,heq⟩ := Finset.mem_map.mp hm
  change (i : ℤ) = n at heq
  omega

/-- Every Laurent polynomial supported in nonnegative degrees is
the image of an ordinary polynomial. -/
theorem polynomial_of_nonnegative (f : LaurentPolynomial K)
    (hf : ∀ n : ℤ, n < 0 → f.coeff n = 0) :
    ∃ a : K[X], a.toLaurent = f := by
  classical
  have hs : (↑f.coeff.support : Set ℤ) ⊆ Set.range (fun n : ℕ => (n : ℤ)) := by
    intro n hn
    have hne : f.coeff n ≠ 0 := Finsupp.mem_support_iff.mp hn
    have hnn : 0 ≤ n := by
      by_contra h
      exact hne (hf n (lt_of_not_ge h))
    exact ⟨n.toNat,Int.toNat_of_nonneg hnn⟩
  let c := Finsupp.comapDomain (fun n : ℕ => (n : ℤ)) f.coeff
    (Nat.cast_injective (R := ℤ)).injOn
  let a : K[X] := (Polynomial.toFinsuppIso K).symm (AddMonoidAlgebra.ofCoeff c)
  have ha : a.toFinsupp = AddMonoidAlgebra.ofCoeff c :=
    (Polynomial.toFinsuppIso K).apply_symm_apply _
  refine ⟨a,?_⟩
  apply LaurentPolynomial.ext
  intro n
  rw [LaurentPolynomial.coeff_toLaurent,ha]
  change Finsupp.mapDomain (fun n : ℕ => (n : ℤ)) c n = f.coeff n
  exact congrArg (fun s : ℤ →₀ K => s n)
    (Finsupp.mapDomain_comapDomain _ (Nat.cast_injective (R := ℤ)) f.coeff hs)

theorem coeff_shift (f : LaurentPolynomial K) (s n : ℤ) :
    (f * LaurentPolynomial.T s).coeff n = f.coeff (n-s) := by
  change (f * AddMonoidAlgebra.single s 1).coeff n = _
  rw [AddMonoidAlgebra.coeff_mul_single_apply,mul_one,sub_eq_add_neg]

/-- The exponents in a reversed, shifted polynomial are bounded above. -/
theorem reversed_shift_coeff (a : K[X]) (s n : ℤ) (hn : s < n) :
    (LaurentPolynomial.invert a.toLaurent * LaurentPolynomial.T s).coeff n = 0 := by
  rw [coeff_shift,LaurentPolynomial.invert_apply]
  exact polynomial_negative_coeff a _ (by omega)

/-- Conversely, every Laurent polynomial supported in degrees at most s
is a reversed polynomial multiplied by T^s. -/
theorem reversed_shift_of_upper_bound (f : LaurentPolynomial K) (s : ℤ)
    (hf : ∀ n : ℤ, s < n → f.coeff n = 0) :
    ∃ a : K[X], f = LaurentPolynomial.invert a.toLaurent * LaurentPolynomial.T s := by
  let h := LaurentPolynomial.invert (f * LaurentPolynomial.T (-s))
  have hpos : ∀ n : ℤ, n < 0 → h.coeff n = 0 := by
    intro n hn
    change (LaurentPolynomial.invert (f * LaurentPolynomial.T (-s))).coeff n = 0
    rw [LaurentPolynomial.invert_apply,coeff_shift]
    exact hf _ (by omega)
  obtain ⟨a,ha⟩ := polynomial_of_nonnegative h hpos
  refine ⟨a,?_⟩
  apply LaurentPolynomial.ext
  intro n
  rw [ha,coeff_shift]
  change f.coeff n = (LaurentPolynomial.invert
    (LaurentPolynomial.invert (f * LaurentPolynomial.T (-s)))).coeff (n-s)
  rw [LaurentPolynomial.invert_apply,LaurentPolynomial.invert_apply,neg_neg,coeff_shift]
  congr 1
  omega

/-- The full even Laurent band is a difference of the two chart images. -/
theorem even_band_surjective (f : LaurentPolynomial K) :
    ∃ a b : K[X], f = a.toLaurent - LaurentPolynomial.invert b.toLaurent := by
  classical
  let pos : LaurentPolynomial K := AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun n => 0 ≤ n))
  let neg : LaurentPolynomial K := AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun n => n < 0))
  have hp : ∀ n : ℤ, n < 0 → pos.coeff n = 0 := by
    intro n hn
    change (f.coeff.filter (fun n => 0 ≤ n)) n = 0
    rw [Finsupp.filter_apply,if_neg (not_le.mpr hn)]
  have hn : ∀ n : ℤ, (0 : ℤ) < n → neg.coeff n = 0 := by
    intro n h
    change (f.coeff.filter (fun n => n < 0)) n = 0
    rw [Finsupp.filter_apply,if_neg (by omega : ¬ n < 0)]
  have he : f = pos + neg := by
    apply LaurentPolynomial.ext
    intro n
    change f.coeff n = (f.coeff.filter (fun n => 0 ≤ n)) n +
      (f.coeff.filter (fun n => n < 0)) n
    by_cases h : 0 ≤ n
    · simp [Finsupp.filter_apply,h,not_lt.mpr h]
    · simp [Finsupp.filter_apply,h,lt_of_not_ge h]
  obtain ⟨a,ha⟩ := polynomial_of_nonnegative pos hp
  obtain ⟨b,hb⟩ := reversed_shift_of_upper_bound neg 0 hn
  rw [LaurentPolynomial.T_zero,mul_one] at hb
  refine ⟨a,-b,?_⟩
  rw [map_neg,map_neg,sub_neg_eq_add,ha,← hb,← he]

/-- The odd Laurent band has exactly the middle g coefficients as
obstructions to belonging to the difference of the chart images. -/
theorem odd_band_kernel (g : ℕ) (f : LaurentPolynomial K) :
    f.coeff ∈ LinearMap.ker (Module53.GenusCoefficients.middleCoefficients K g) ↔
      ∃ a b : K[X], f = a.toLaurent -
        LaurentPolynomial.invert b.toLaurent * LaurentPolynomial.T (-(g : ℤ)-1) := by
  rw [Module53.GenusCoefficients.middle_kernel_iff]
  constructor
  · rintro ⟨a,b,he,ha,hb⟩
    obtain ⟨x,hx⟩ := polynomial_of_nonnegative (AddMonoidAlgebra.ofCoeff a) ha
    obtain ⟨y,hy⟩ := reversed_shift_of_upper_bound (AddMonoidAlgebra.ofCoeff b)
      (-(g : ℤ)-1) hb
    refine ⟨x,-y,?_⟩
    rw [map_neg,map_neg,neg_mul,sub_neg_eq_add,hx,← hy]
    apply LaurentPolynomial.ext
    intro n
    change f.coeff n = a n + b n
    exact congrArg (fun z : ℤ →₀ K => z n) he
  · rintro ⟨a,b,rfl⟩
    refine ⟨a.toLaurent.coeff,
      -(LaurentPolynomial.invert b.toLaurent * LaurentPolynomial.T (-(g : ℤ)-1)).coeff,
      ?_,polynomial_negative_coeff a,?_⟩
    · rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg]
    · intro n hn
      change -((LaurentPolynomial.invert b.toLaurent *
        LaurentPolynomial.T (-(g : ℤ)-1)).coeff n) = 0
      rw [reversed_shift_coeff b _ _ hn,neg_zero]

end
end PaperIIClean.Module73
#print axioms PaperIIClean.Module73.polynomial_of_nonnegative
#print axioms PaperIIClean.Module73.reversed_shift_of_upper_bound
#print axioms PaperIIClean.Module73.even_band_surjective
#print axioms PaperIIClean.Module73.odd_band_kernel

/-! Module 74: compare the actual two-chart additive Cech quotient with
the Laurent middle band. The comparison with derived sheaf cohomology,
and hence geometric genus, remains a separate obligation. -/
namespace PaperIIClean.Module74
open Polynomial LaurentPolynomial
noncomputable section
universe u
variable {K : Type u} [Field K]

local notation "e" => Module53.GenusOverlap.baseLaurentEquiv (K := K)

theorem baseLift_laurent (a : K[X]) :
    e (Module71.baseLift a) = a.toLaurent := by
  change e (algebraMap K[X] (Module51.BaseOverlap K) a) = _
  rw [AlgEquiv.commutes, LaurentPolynomial.algebraMap_eq_toLaurent]

/-- The reciprocal map on the actual localized base is Laurent inversion. -/
theorem reciprocal_laurent (a : Module51.BaseOverlap K) :
    e (Module51.baseReciprocal a) = LaurentPolynomial.invert (e a) := by
  have h : (e).toRingHom.comp (Module51.baseReciprocal (K := K)) =
      (LaurentPolynomial.invert (R := K)).toRingHom.comp (e).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
    apply Polynomial.ringHom_ext
    · intro k
      change e (Module51.baseReciprocal (Module51.baseConstants k)) =
        LaurentPolynomial.invert (e (Module51.baseConstants k))
      rw [Module51.baseReciprocal_constants, Module53.GenusOverlap.baseLaurent_constants,
        LaurentPolynomial.invert_C]
    · change e (Module51.baseReciprocal (Module51.baseZ (K := K))) =
        LaurentPolynomial.invert (e (Module51.baseZ (K := K)))
      rw [Module51.baseReciprocal_Z, Module53.GenusOverlap.baseLaurent_inv,
        Module53.GenusOverlap.baseLaurent_Z, LaurentPolynomial.invert_T]
  exact congrArg (fun f : Module51.BaseOverlap K →+* LaurentPolynomial K => f a) h

theorem reciprocalLift_laurent (a : K[X]) :
    e (Module71.reciprocalLift a) = LaurentPolynomial.invert a.toLaurent := by
  unfold Module71.reciprocalLift
  rw [reciprocal_laurent, baseLift_laurent]

theorem even_difference_laurent (a b : K[X]) :
    e (Module71.baseLift a - Module71.reciprocalLift b) =
      a.toLaurent - LaurentPolynomial.invert b.toLaurent := by
  rw [map_sub, baseLift_laurent, reciprocalLift_laurent]

theorem odd_difference_laurent (g : ℕ) (a b : K[X]) :
    e (Module71.baseLift a - Module71.reciprocalLift b *
      (Module51.baseInvZ (K := K))^(g+1)) =
      a.toLaurent - LaurentPolynomial.invert b.toLaurent *
        LaurentPolynomial.T (-(g : ℤ)-1) := by
  rw [map_sub, map_mul, map_pow, baseLift_laurent, reciprocalLift_laurent,
    Module53.GenusOverlap.baseLaurent_inv, LaurentPolynomial.T_pow]
  have hexp : ((g + 1 : ℕ) : ℤ) * (-1 : ℤ) = -(g : ℤ) - 1 := by omega
  rw [hexp]

/-- The even overlap coordinate is always killed in the Cech quotient. -/
theorem even_coordinate_difference (a : Module51.BaseOverlap K) :
    ∃ x y : K[X], a = Module71.baseLift x - Module71.reciprocalLift y := by
  obtain ⟨x,y,h⟩ := Module73.even_band_surjective (e a)
  refine ⟨x,y,(e).injective ?_⟩
  rw [even_difference_laurent]
  exact h

/-- The actual odd overlap coordinate is a coboundary exactly when its
middle Laurent coefficients vanish. -/
theorem odd_coordinate_difference (g : ℕ) (b : Module51.BaseOverlap K) :
    (e b).coeff ∈ LinearMap.ker (Module53.GenusCoefficients.middleCoefficients K g) ↔
      ∃ x y : K[X], b = Module71.baseLift x - Module71.reciprocalLift y *
        (Module51.baseInvZ (K := K))^(g+1) := by
  rw [Module73.odd_band_kernel]
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨x,y,(e).injective ?_⟩
    rw [odd_difference_laurent]
    exact h
  · rintro ⟨x,y,h⟩
    exact ⟨x,y, (congrArg (fun z : Module51.BaseOverlap K => e z) h).trans
      (odd_difference_laurent g x y)⟩

/-- Zero classes in the actual two-chart Cech cokernel are detected
precisely by the g surviving Laurent coefficients of the odd coordinate. -/
theorem cech_zero_iff_middle (P : K[X]) (g : ℕ)
    (hd : P.natDegree = 2*(g+1)) (a b : Module51.BaseOverlap K) :
    (Module71.overlapPair P a b : Module71.CechOne P g hd) = 0 ↔
      (e b).coeff ∈ LinearMap.ker (Module53.GenusCoefficients.middleCoefficients K g) := by
  rw [Module71.cech_class_zero_iff, odd_coordinate_difference]
  constructor
  · rintro ⟨x,y,z,w,ha,hb⟩
    exact ⟨y,w,hb⟩
  · rintro ⟨y,w,hb⟩
    obtain ⟨x,z,ha⟩ := even_coordinate_difference a
    exact ⟨x,y,z,w,ha,hb⟩

/-- Every possible vector of middle coefficients is realized by an
element of the actual base overlap ring. -/
theorem middle_coordinate_surjective (g : ℕ) :
    Function.Surjective (fun b : Module51.BaseOverlap K =>
      Module53.GenusCoefficients.middleCoefficients K g (e b).coeff) := by
  intro v
  obtain ⟨f,hf⟩ := Module53.GenusCoefficients.middleCoefficients_surjective K g v
  refine ⟨(e).symm (AddMonoidAlgebra.ofCoeff f),?_⟩
  change Module53.GenusCoefficients.middleCoefficients K g
    (e ((e).symm (AddMonoidAlgebra.ofCoeff f))).coeff = v
  rw [AlgEquiv.apply_symm_apply]
  exact hf

end
end PaperIIClean.Module74

#print axioms PaperIIClean.Module74.reciprocal_laurent
#print axioms PaperIIClean.Module74.odd_difference_laurent
#print axioms PaperIIClean.Module74.even_coordinate_difference
#print axioms PaperIIClean.Module74.odd_coordinate_difference
#print axioms PaperIIClean.Module74.cech_zero_iff_middle
#print axioms PaperIIClean.Module74.middle_coordinate_surjective
