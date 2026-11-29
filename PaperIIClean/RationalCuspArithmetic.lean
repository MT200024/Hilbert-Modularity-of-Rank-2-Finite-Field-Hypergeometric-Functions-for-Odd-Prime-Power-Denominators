import PaperIIClean.CompletedCuspParity
import PaperIIClean.PadicBaseCompletion
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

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
