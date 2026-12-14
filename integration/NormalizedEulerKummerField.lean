import PaperIIClean.GPRVGeometricIrreducibility
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-! Construct the actual function field of the manuscript's normalized
Euler equation over K(x), not an arbitrary ambient field. The subsequent
normalization-to-scheme identification and involution are separate. -/
namespace PaperIIExternal.NormalizedEuler
open Polynomial
noncomputable section
universe u

variable (K : Type u) [Field K] (xi : K) (N : ℕ)

def radicand : RatFunc K :=
  RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) / (1 - RatFunc.X)

def kummerPolynomial : Polynomial (RatFunc K) :=
  X^N - C (radicand K xi)

abbrev EulerField := AdjoinRoot (kummerPolynomial K xi N)

theorem primePower_irreducible (p a : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (ha : a ≠ 0) :
    Irreducible (kummerPolynomial K xi (p^a)) :=
  PaperIIClean.Step10.eulerKummer_irreducible K xi p a hp hp2 ha

/-- This is a concrete field instance on the Kummer quotient, not a
postulated field or an extra non-power hypothesis. -/
def primePower_field (p a : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (ha : a ≠ 0) : Field (EulerField K xi (p^a)) := by
  letI : Fact (Irreducible (kummerPolynomial K xi (p^a))) :=
    ⟨primePower_irreducible K xi p a hp hp2 ha⟩
  infer_instance

def xCoordinate : EulerField K xi N :=
  algebraMap (RatFunc K) (EulerField K xi N) RatFunc.X

def uCoordinate : EulerField K xi N :=
  AdjoinRoot.root (kummerPolynomial K xi N)

section FieldProperties
variable [Fact (Irreducible (kummerPolynomial K xi N))]

theorem uCoordinate_pow :
    uCoordinate K xi N ^ N =
      algebraMap (RatFunc K) (EulerField K xi N) (radicand K xi) := by
  have h := AdjoinRoot.eval₂_root (kummerPolynomial K xi N)
  change ((X : Polynomial (RatFunc K))^N - C (radicand K xi)).eval₂
    (algebraMap (RatFunc K) (EulerField K xi N)) (uCoordinate K xi N) = 0 at h
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

theorem xCoordinate_ne_zero : xCoordinate K xi N ≠ 0 := by
  intro h
  apply RatFunc.X_ne_zero (K := K)
  apply (algebraMap (RatFunc K) (EulerField K xi N)).injective
  exact h.trans (map_zero _).symm

theorem uCoordinate_ne_zero (hN : N ≠ 0) : uCoordinate K xi N ≠ 0 := by
  have hr : radicand K xi ≠ 0 := by
    intro h
    have hv := PaperIIClean.Step9.euler_value K xi
    change RatFunc.polynomialValuationX K (radicand K xi) = WithZero.exp (-1 : ℤ) at hv
    rw [h, map_zero] at hv
    have hlog := congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) hv
    rw [WithZero.log_exp] at hlog
    have hz : WithZero.log (0 : WithZero (Multiplicative ℤ)) = 0 := rfl
    rw [hz] at hlog
    omega
  intro hu
  have h := uCoordinate_pow K xi N
  rw [hu, zero_pow hN] at h
  exact hr ((algebraMap (RatFunc K) (EulerField K xi N)).injective
    (h.symm.trans (map_zero _).symm))

theorem uCoordinate_generates :
    IntermediateField.adjoin (RatFunc K) ({uCoordinate K xi N} : Set (EulerField K xi N)) = ⊤ :=
  IntermediateField.adjoin_root_eq_top (kummerPolynomial K xi N)

/-- Both manuscript coordinates generate the concrete Kummer function
field over the original constant field, using the polynomial and
rational-function quotient presentations. -/
theorem eulerCoordinates_generate :
    IntermediateField.adjoin K
      ({uCoordinate K xi N, xCoordinate K xi N} : Set (EulerField K xi N)) = ⊤ := by
  let E := EulerField K xi N
  let S := IntermediateField.adjoin K ({uCoordinate K xi N,xCoordinate K xi N} : Set E)
  let i : RatFunc K →+* E := algebraMap _ _
  have hx' : xCoordinate K xi N ∈ S :=
    IntermediateField.subset_adjoin K _ (by simp)
  have hx : i RatFunc.X ∈ S := hx'
  have hu : uCoordinate K xi N ∈ S :=
    IntermediateField.subset_adjoin K _ (by simp)
  have hpoly (f : K[X]) : i (algebraMap K[X] (RatFunc K) f) ∈ S := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      simpa only [map_add] using S.add_mem hf hg
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        map_mul, map_pow]
      have hc : i (RatFunc.C c) ∈ S := by
        change algebraMap K E c ∈ S
        exact S.algebraMap_mem c
      exact S.mul_mem hc (_root_.pow_mem hx n)
  have hbase (b : RatFunc K) : i b ∈ S := by
    rw [← RatFunc.num_div_denom b, map_div₀]
    exact S.div_mem (hpoly _) (hpoly _)
  apply top_unique
  intro y _
  change y ∈ S
  refine AdjoinRoot.induction_on (kummerPolynomial K xi N) y ?_
  intro f
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simpa only [map_add] using S.add_mem hf hg
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    change i c * uCoordinate K xi N ^ n ∈ S
    exact S.mul_mem (hbase c) (_root_.pow_mem hu n)

end FieldProperties
end
end PaperIIExternal.NormalizedEuler

#print axioms PaperIIExternal.NormalizedEuler.radicand
#print axioms PaperIIExternal.NormalizedEuler.kummerPolynomial
#print axioms PaperIIExternal.NormalizedEuler.primePower_irreducible
#print axioms PaperIIExternal.NormalizedEuler.primePower_field
#print axioms PaperIIExternal.NormalizedEuler.xCoordinate
#print axioms PaperIIExternal.NormalizedEuler.uCoordinate
#print axioms PaperIIExternal.NormalizedEuler.uCoordinate_pow
#print axioms PaperIIExternal.NormalizedEuler.xCoordinate_ne_zero
#print axioms PaperIIExternal.NormalizedEuler.uCoordinate_ne_zero
#print axioms PaperIIExternal.NormalizedEuler.uCoordinate_generates
#print axioms PaperIIExternal.NormalizedEuler.eulerCoordinates_generate
