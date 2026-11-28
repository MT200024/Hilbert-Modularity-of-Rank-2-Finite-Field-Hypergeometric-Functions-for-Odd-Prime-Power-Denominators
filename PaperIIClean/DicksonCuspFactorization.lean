import PaperIIClean.DicksonCoefficientValuations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic

/-! Paper II, eq:Dplus-factor and eq:Dminus-factor.
Simultaneous factorization of the actual scalar-extended Dickson polynomial.
The index i in range (N/2) denotes the manuscript's j=i+1.
-/
namespace PaperIIClean.Module28
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Subtracting a polynomial of strictly smaller degree preserves degree and monicity. -/
theorem monic_sub_lower (P Q : K[X]) (hP : P.Monic)
    (h : Q.natDegree < P.natDegree) :
    (P-Q).Monic ∧ (P-Q).natDegree = P.natDegree := by
  have hd : (P-Q).natDegree = P.natDegree := by
    rw [sub_eq_add_neg]
    apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
    simpa only [natDegree_neg] using h
  refine ⟨?_, hd⟩
  change (P-Q).coeff (P-Q).natDegree = 1
  rw [hd, coeff_sub, hP.coeff_natDegree, coeff_eq_zero_of_natDegree_lt h, sub_zero]

/-- The actual Dickson polynomial has degree n and is monic for n>0. -/
theorem D_degree_monic (K : Type*) [Field K] (n : ℕ) :
    (Module26.D K n).natDegree = n ∧
    (Module26.D K (n+1)).natDegree = n+1 ∧ (Module26.D K (n+1)).Monic := by
  induction n with
  | zero => simp [Module26.D_zero, Module26.D_one]
  | succ n ih =>
    have hm : (X * Module26.D K (n+1)).Monic := monic_X.mul ih.2.2
    have hd : (X * Module26.D K (n+1)).natDegree = n+1+1 := by
      rw [monic_X.natDegree_mul ih.2.2, natDegree_X, ih.2.1]
      omega
    have hl : (Module26.D K n).natDegree < (X * Module26.D K (n+1)).natDegree := by
      rw [ih.1, hd]
      omega
    obtain ⟨hm', hd'⟩ := monic_sub_lower _ _ hm hl
    rw [Module26.D_recurrence]
    exact ⟨ih.2.1, hd'.trans hd, hm'⟩

theorem D_monic (K : Type*) [Field K] {n : ℕ} (hn : 0 < n) :
    (Module26.D K n).Monic := by
  cases n with
  | zero => omega
  | succ n => exact (D_degree_monic K n).2.2

/-- Adding or subtracting the cusp value does not change degree or monicity. -/
theorem shifted_D (K : Type*) [Field K] {n : ℕ} (hn : 0 < n) (e : K) :
    (Module26.D K n-C e).Monic ∧ (Module26.D K n-C e).natDegree = n := by
  have h : (C e : K[X]).natDegree < (Module26.D K n).natDegree := by
    rw [natDegree_C, (D_degree_monic K n).1]
    exact hn
  obtain ⟨hm, hd⟩ := monic_sub_lower _ _ (D_monic K hn) h
  exact ⟨hm, hd.trans (D_degree_monic K n).1⟩

/-- Removing a double factor at a different point preserves a root. -/
theorem remove_double_root {P Q : K[X]} {a b : K}
    (hP : P = (X-C a)^2*Q) (hab : b ≠ a) (hr : P.eval b = 0) :
    Q.eval b = 0 := by
  have h : (b-a)^2*Q.eval b = 0 := by
    simpa only [hP, eval_mul, eval_pow, eval_sub, eval_X, eval_C] using hr
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hab))

/-- Removing a double factor at another point also preserves the vanishing derivative. -/
theorem remove_double_derivative {P Q : K[X]} {a b : K}
    (hP : P = (X-C a)^2*Q) (hab : b ≠ a)
    (hr : P.eval b = 0) (hd : (derivative P).eval b = 0) :
    (derivative Q).eval b = 0 := by
  have hq := remove_double_root hP hab hr
  have h : (b-a)^2*(derivative Q).eval b = 0 := by
    simpa only [hP, derivative_mul, eval_add, eval_mul, eval_pow,
      eval_sub, eval_X, eval_C, hq, mul_zero, zero_add, add_zero] using hd
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hab))

/-- The product of the distinct linear centre factors. -/
def G (s : Finset ℕ) (f : ℕ → K) : K[X] := ∏ i ∈ s, (X-C (f i))

/-- The product of squared factors equals the square of G. -/
theorem squared_product (s : Finset ℕ) (f : ℕ → K) :
    (∏ i ∈ s, (X-C (f i))^2) = (G s f)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [G]
  | @insert i s hi ih =>
    calc
      (∏ j ∈ insert i s, (X-C (f j))^2) = (X-C (f i))^2 * (∏ j ∈ s, (X-C (f j))^2) := by
        rw [Finset.prod_insert hi]
      _ = (X-C (f i))^2 * (G s f)^2 := by rw [ih]
      _ = (G (insert i s) f)^2 := by
        simp only [G, Finset.prod_insert hi, mul_pow]

/-- Monicity and degree of the product of linear factors. -/
theorem G_monic_degree (s : Finset ℕ) (f : ℕ → K) :
    (G s f).Monic ∧ (G s f).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [G]
  | @insert i s hi ih =>
    have he : G (insert i s) f = (X-C (f i))*G s f := by
      simp [G, Finset.prod_insert hi]
    rw [he]
    refine ⟨(monic_X_sub_C _).mul ih.1, ?_⟩
    rw [(monic_X_sub_C (f i)).natDegree_mul ih.1, natDegree_X_sub_C,
      ih.2, Finset.card_insert_of_notMem hi]
    omega

/-- All the double factors and a distinct simple factor divide the polynomial simultaneously.
The induction uses vanishing of P and P' rather than an assumed factorization. -/
theorem simultaneous_dvd (s : Finset ℕ) (f : ℕ → K) (e : K) (P : K[X])
    (hinj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ f j)
    (hsep : ∀ i ∈ s, e ≠ f i) (he : P.eval e = 0)
    (hr : ∀ i ∈ s, P.eval (f i) = 0)
    (hd : ∀ i ∈ s, (derivative P).eval (f i) = 0) :
    (X-C e)*(∏ i ∈ s, (X-C (f i))^2) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    exact Polynomial.dvd_iff_isRoot.mpr he
  | @insert i s hi ih =>
    have hii : i ∈ insert i s := Finset.mem_insert_self i s
    obtain ⟨Q, hQ⟩ := Module26.double_factor P (f i) (hr i hii) (hd i hii)
    have hs : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hne : ∀ j ∈ s, f j ≠ f i := by
      intro j hj
      apply hinj j (hs j hj) i hii
      intro hji
      subst j
      exact hi hj
    have hdiv := ih Q (fun j hj k hk hjk => hinj j (hs j hj) k (hs k hk) hjk)
      (fun j hj => hsep j (hs j hj))
      (remove_double_root hQ (hsep i hii) he)
      (fun j hj => remove_double_root hQ (hne j hj) (hr j (hs j hj)))
      (fun j hj => remove_double_derivative hQ (hne j hj) (hr j (hs j hj)) (hd j (hs j hj)))
    obtain ⟨T, hT⟩ := hdiv
    refine ⟨T, ?_⟩
    rw [Finset.prod_insert hi, hQ, hT]
    ring

/-- Monicity and the precise total degree give equality, not merely divisibility. -/
theorem simultaneous_factorization (s : Finset ℕ) (f : ℕ → K) (e : K) (P : K[X])
    (hm : P.Monic) (hn : P.natDegree = 1+2*s.card)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ f j)
    (hsep : ∀ i ∈ s, e ≠ f i) (he : P.eval e = 0)
    (hr : ∀ i ∈ s, P.eval (f i) = 0)
    (hd : ∀ i ∈ s, (derivative P).eval (f i) = 0) :
    P = (X-C e)*(G s f)^2 := by
  have hdiv := simultaneous_dvd s f e P hinj hsep he hr hd
  rw [squared_product] at hdiv
  have hG := G_monic_degree s f
  have hF := (monic_X_sub_C e).mul (hG.1.pow 2)
  have hdeg : ((X-C e)*(G s f)^2).natDegree = 1+2*s.card := by
    rw [(monic_X_sub_C e).natDegree_mul (hG.1.pow 2), natDegree_X_sub_C,
      hG.1.natDegree_pow, hG.2]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hF hm hdiv (by rw [hn, hdeg])

/-- The manuscript's index interval in the zero-based representation. -/
theorem half_index {N i : ℕ} (hodd : Odd N) (hi : i ∈ Finset.range (N/2)) :
    0 < i+1 ∧ 2*(i+1) < N := by
  have hi' := Finset.mem_range.mp hi
  obtain ⟨r, hr⟩ := hodd
  omega

/-- No positive half-range centre is either endpoint. -/
theorem centre_not_endpoint {z : K} {N j : ℕ} (hz : IsPrimitiveRoot z N)
    (hj : 0 < j) (hh : 2*j < N) :
    Module25.centrePlus z j ≠ 2 ∧ Module25.centrePlus z j ≠ -2 := by
  have hu := pow_ne_zero j (hz.ne_zero (show N ≠ 0 by omega))
  have hdiff := Module26.difference_ne_zero (z^j) hu (Module26.indexed_square_ne_one hz hj hh)
  have hsq : (Module25.centrePlus z j)^2-4 ≠ 0 := by
    unfold Module25.centrePlus
    rw [Module9.centre_square_factor (z^j) hu]
    exact pow_ne_zero _ hdiff
  constructor <;> intro h <;> apply hsq <;> rw [h] <;> ring

/-- An actual quadratic factor forces both the root and derivative to vanish. -/
theorem double_factor_vanish {P H : K[X]} {c : K} (h : P = (X-C c)^2*H) :
    P.eval c = 0 ∧ (derivative P).eval c = 0 := by
  constructor
  · simp [h]
  · simp [h, pow_two, derivative_mul]

/-- The complete positive-centre factorization, eq:Dminus-factor. -/
theorem D_minus_factor [CharZero K] {z : K} {N : ℕ} (hz : IsPrimitiveRoot z N)
    (hodd : Odd N) :
    Module26.D K N-C 2 = (X-C 2)*(G (Finset.range (N/2)) (fun i => Module25.centrePlus z (i+1)))^2 := by
  have hN : 0 < N := by obtain ⟨r, hr⟩ := hodd; omega
  have hshift := shifted_D K hN (2 : K)
  have hsize : N = 1+2*(Finset.range (N/2)).card := by
    rw [Finset.card_range]
    obtain ⟨r, hr⟩ := hodd
    omega
  apply simultaneous_factorization _ _ _ _ hshift.1 (hshift.2.trans hsize)
  · intro i hi j hj hij
    have hi' := half_index hodd hi
    have hj' := half_index hodd hj
    exact Module25.indexed_centres_distinct hz hi'.1 hi'.2 hj'.2 (by omega)
  · intro i hi
    have h := half_index hodd hi
    exact (centre_not_endpoint hz h.1 h.2).1.symm
  · simp [Module27.endpoint_plus_value]
  · intro i hi
    have h := half_index hodd hi
    obtain ⟨_H, hH, _⟩ := Module26.positive_centre_factor hz h.1 h.2
    exact (double_factor_vanish hH).1
  · intro i hi
    have h := half_index hodd hi
    obtain ⟨_H, hH, _⟩ := Module26.positive_centre_factor hz h.1 h.2
    exact (double_factor_vanish hH).2

/-- The complete negative-centre factorization, eq:Dplus-factor. -/
theorem D_plus_factor [CharZero K] {z : K} {N : ℕ} (hz : IsPrimitiveRoot z N)
    (hodd : Odd N) :
    Module26.D K N+C 2 = (X+C 2)*(G (Finset.range (N/2)) (fun i => Module25.centreMinus z (i+1)))^2 := by
  have hN : 0 < N := by obtain ⟨r, hr⟩ := hodd; omega
  have hshift := shifted_D K hN (-2 : K)
  have hsize : N = 1+2*(Finset.range (N/2)).card := by
    rw [Finset.card_range]
    obtain ⟨r, hr⟩ := hodd
    omega
  have h : Module26.D K N-C (-2) = (X-C (-2)) *
      (G (Finset.range (N/2)) (fun i => Module25.centreMinus z (i+1)))^2 := by
    apply simultaneous_factorization _ _ _ _ hshift.1 (hshift.2.trans hsize)
    · intro i hi j hj hij heq
      have hi' := half_index hodd hi
      have hj' := half_index hodd hj
      apply Module25.indexed_centres_distinct hz hi'.1 hi'.2 hj'.2 (show i+1 ≠ j+1 by omega)
      exact neg_injective (show -Module25.centrePlus z (i+1) = -Module25.centrePlus z (j+1) from heq)
    · intro i hi heq
      have hi' := half_index hodd hi
      apply (centre_not_endpoint hz hi'.1 hi'.2).1
      exact neg_injective (show -(Module25.centrePlus z (i+1)) = -(2 : K) from heq.symm)
    · rw [eval_sub, eval_C, Module27.endpoint_minus_value, hodd.neg_pow, one_pow]
      ring
    · intro i hi
      have h := half_index hodd hi
      obtain ⟨H, hH, _⟩ := Module26.negative_centre_factor hz hodd h.1 h.2
      exact (double_factor_vanish (show Module26.D K N-C (-2) = (X-C (Module25.centreMinus z (i+1)))^2*H by simpa only [map_neg, sub_neg_eq_add] using hH)).1
    · intro i hi
      have h := half_index hodd hi
      obtain ⟨H, hH, _⟩ := Module26.negative_centre_factor hz hodd h.1 h.2
      exact (double_factor_vanish (show Module26.D K N-C (-2) = (X-C (Module25.centreMinus z (i+1)))^2*H by simpa only [map_neg, sub_neg_eq_add] using hH)).2
  simpa only [map_neg, sub_neg_eq_add] using h

/-- Derivative at a simple endpoint extracts the squared product value. -/
theorem simple_factor_derivative (P Q : K[X]) (e : K) (h : P = (X-C e)*Q^2) :
    (derivative P).eval e = (Q.eval e)^2 := by
  simp [h, derivative_mul]

/-- The simple positive-centre coefficient used for the rescaling. -/
theorem G_plus_value_square [CharZero K] {z : K} {N : ℕ} (hz : IsPrimitiveRoot z N)
    (hodd : Odd N) : ((G (Finset.range (N/2)) (fun i => Module25.centrePlus z (i+1))).eval 2)^2 = (N : K)^2 := by
  have h := simple_factor_derivative _ _ 2 (D_minus_factor hz hodd)
  rw [derivative_sub, derivative_C, sub_zero, Module27.endpoint_plus_derivative] at h
  exact h.symm

/-- The simple negative-centre coefficient used for the rescaling. -/
theorem G_minus_value_square [CharZero K] {z : K} {N : ℕ} (hz : IsPrimitiveRoot z N)
    (hodd : Odd N) : ((G (Finset.range (N/2)) (fun i => Module25.centreMinus z (i+1))).eval (-2))^2 = (N : K)^2 := by
  have hf : Module26.D K N+C 2 = (X-C (-2))*(G (Finset.range (N/2)) (fun i => Module25.centreMinus z (i+1)))^2 := by
    simpa only [map_neg, sub_neg_eq_add] using D_plus_factor hz hodd
  have h := simple_factor_derivative _ _ (-2) hf
  rw [derivative_add, derivative_C, add_zero, Module27.odd_endpoint_derivative N hodd] at h
  exact h.symm

end
end PaperIIClean.Module28

#print axioms PaperIIClean.Module28.monic_sub_lower
#print axioms PaperIIClean.Module28.D_degree_monic
#print axioms PaperIIClean.Module28.D_monic
#print axioms PaperIIClean.Module28.shifted_D
#print axioms PaperIIClean.Module28.remove_double_root
#print axioms PaperIIClean.Module28.remove_double_derivative
#print axioms PaperIIClean.Module28.G
#print axioms PaperIIClean.Module28.squared_product
#print axioms PaperIIClean.Module28.G_monic_degree
#print axioms PaperIIClean.Module28.simultaneous_dvd
#print axioms PaperIIClean.Module28.simultaneous_factorization
#print axioms PaperIIClean.Module28.half_index
#print axioms PaperIIClean.Module28.centre_not_endpoint
#print axioms PaperIIClean.Module28.double_factor_vanish
#print axioms PaperIIClean.Module28.D_minus_factor
#print axioms PaperIIClean.Module28.D_plus_factor
#print axioms PaperIIClean.Module28.simple_factor_derivative
#print axioms PaperIIClean.Module28.G_plus_value_square
#print axioms PaperIIClean.Module28.G_minus_value_square
