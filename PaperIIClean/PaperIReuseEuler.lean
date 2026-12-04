import PaperIIClean.GPRVEisensteinAtZero
import Mathlib

/-! Paper I mathematical reuse: monic Euler branch model, Eisenstein
at x=0, and tame derivative. Inspired by AxiomProver's EulerCover/
Integrality, Smoothness and TameBranch modules. This is an independently
formulated construction for the normalized equation of Paper II. -/
namespace PaperIIClean.Manuscript.PaperIReuse
open Polynomial
noncomputable section
variable (F : Type*) [Field F]

def rescaledEulerRadicand (N : ℕ) (xi : F) : Polynomial F :=
  X * ((1-C xi*X)*(1-X)^(N-1))

def rescaledEulerPolynomial (N : ℕ) (xi : F) : Polynomial (Polynomial F) :=
  X^N-C (rescaledEulerRadicand F N xi)

theorem rescaled_euler_coeff_one (N : ℕ) (xi : F) :
    (rescaledEulerRadicand F N xi).coeff 1 = 1 := by
  rw [rescaledEulerRadicand, coeff_X_mul]
  simp [coeff_zero_eq_eval_zero]

theorem rescaled_euler_simple_zero (N : ℕ) (xi : F) :
    (X : Polynomial F) ∣ rescaledEulerRadicand F N xi ∧
    ¬ (X : Polynomial F)^2 ∣ rescaledEulerRadicand F N xi := by
  constructor
  · exact ⟨(1-C xi*X)*(1-X)^(N-1),rfl⟩
  · intro h
    have hc := Polynomial.X_pow_dvd_iff.mp h 1 (by decide)
    rw [rescaled_euler_coeff_one] at hc
    exact one_ne_zero hc

theorem rescaled_euler_eisenstein (N : ℕ) (xi : F) (hN : N ≠ 0) :
    (rescaledEulerPolynomial F N xi).IsEisensteinAt
      (Ideal.span {(X : Polynomial F)}) := by
  have hm : (rescaledEulerPolynomial F N xi).Monic :=
    Polynomial.monic_X_pow_sub_C _ hN
  have hd : (rescaledEulerPolynomial F N xi).natDegree = N :=
    Polynomial.natDegree_X_pow_sub_C
  have h0 : (rescaledEulerPolynomial F N xi).coeff 0 =
      -rescaledEulerRadicand F N xi := by
    simp [rescaledEulerPolynomial, coeff_X_pow, Ne.symm hN]
  obtain ⟨hdiv,hnodiv⟩ := rescaled_euler_simple_zero F N xi
  refine ⟨?_,?_,?_⟩
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    simp [X_dvd_iff]
  · intro j hj
    rw [hd] at hj
    by_cases h : j = 0
    · subst j
      rw [Ideal.mem_span_singleton,h0]
      exact dvd_neg.mpr hdiv
    · have hne : j ≠ N := by omega
      have hz : (rescaledEulerPolynomial F N xi).coeff j = 0 := by
        simp [rescaledEulerPolynomial, coeff_X_pow, coeff_C, h, hne]
      rw [hz]
      exact Ideal.zero_mem _
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,h0]
    exact fun h => hnodiv (dvd_neg.mp h)

theorem rescaled_euler_irreducible (N : ℕ) (xi : F) (hN : N ≠ 0) :
    Irreducible (rescaledEulerPolynomial F N xi) := by
  have hp : (Ideal.span {(X : Polynomial F)}).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.irreducible_X.prime
  have hm : (rescaledEulerPolynomial F N xi).Monic :=
    Polynomial.monic_X_pow_sub_C _ hN
  apply (rescaled_euler_eisenstein F N xi hN).irreducible hp hm.isPrimitive
  rw [show (rescaledEulerPolynomial F N xi).natDegree = N from
    Polynomial.natDegree_X_pow_sub_C]
  omega

theorem rescaled_euler_domain (N : ℕ) (xi : F) (hN : N ≠ 0) :
    IsDomain (AdjoinRoot (rescaledEulerPolynomial F N xi)) :=
  AdjoinRoot.isDomain_of_prime (rescaled_euler_irreducible F N xi hN).prime

/-- Actual coordinate change Y=(1-x)U on the denominator-open chart. -/
theorem rescaled_euler_equation (n : ℕ) (xi x U : F) (hx : x ≠ 1) :
    (1-x)*U^(n+1) = x*(1-xi*x) ↔
    ((1-x)*U)^(n+1) = (rescaledEulerRadicand F (n+1) xi).eval x := by
  have hd : 1-x ≠ 0 := sub_ne_zero.mpr hx.symm
  have he : (rescaledEulerRadicand F (n+1) xi).eval x =
      (1-x)^n * (x*(1-xi*x)) := by
    simp [rescaledEulerRadicand]
    ring
  rw [he,mul_pow,pow_succ (1-x),mul_assoc]
  constructor
  · intro h
    rw [h]
  · intro h
    exact mul_left_cancel₀ (pow_ne_zero _ hd) h

/-- On the branch complement the derivative is nonzero, provided N is
invertible. This is the local tame/etale criterion, not a ramification theorem. -/
theorem tame_derivative_nonzero (N : ℕ) (r U : F)
    (hN : (N : F) ≠ 0) (hU : U ≠ 0) :
    (derivative ((X : Polynomial F)^N - C r)).eval U ≠ 0 := by
  simp only [derivative_sub,derivative_X_pow,derivative_C,sub_zero,eval_mul,
    eval_C,eval_pow,eval_X]
  exact mul_ne_zero hN (pow_ne_zero _ hU)

end
end PaperIIClean.Manuscript.PaperIReuse
#print axioms PaperIIClean.Manuscript.PaperIReuse.rescaled_euler_domain
#print axioms PaperIIClean.Manuscript.PaperIReuse.rescaled_euler_equation
#print axioms PaperIIClean.Manuscript.PaperIReuse.tame_derivative_nonzero
