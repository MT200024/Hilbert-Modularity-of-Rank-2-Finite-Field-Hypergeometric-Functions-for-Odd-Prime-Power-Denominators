import PaperIIClean.DicksonCuspFactorization
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-! Paper II, prop:twin-splitting-zero and prop:ternary-twins.
Actual integral polynomials and their coefficientwise reductions.
Existence of the scales and strict valuation comparisons in the relevant
finite extension, and Hensel lifting itself, remain subsequent obligations. -/
namespace PaperIIClean.Module29
open Polynomial WithZero
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
variable (w : Valuation K ℤᵐ⁰)
local notation "O" => w.valuationSubring
local notation "M" => IsLocalRing.maximalIdeal ↥O
local notation "red" => Ideal.Quotient.mk M

/-- A coefficient of strictly smaller multiplicative value belongs to the maximal ideal. -/
theorem ratio_small {b d : K} (h : w b < w d) : w (b/d) < 1 := by
  have hd : 0 < w d := lt_of_le_of_lt zero_le h
  rw [map_div₀]
  exact (div_lt_iff₀ hd).2 (by simpa only [one_mul] using h)

/-- Embed a small coefficient in the valuation ring, with a total zero fallback. -/
def smallCoeff (x : K) : ↥O :=
  if h : w x < 1 then ⟨x, (w.mem_valuationSubring_iff x).2 h.le⟩ else 0

/-- The fallback is never used under the strict valuation hypothesis. -/
theorem smallCoeff_coe {x : K} (h : w x < 1) :
    (w.valuationSubring).subtype (smallCoeff w x) = x := by
  simp [smallCoeff, h]

/-- Every small coefficient reduces to zero. -/
theorem smallCoeff_reduction (x : K) : red (smallCoeff w x) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  by_cases h : w x < 1
  · apply (Valuation.mem_maximalIdeal_iff K w).2
    change w ((w.valuationSubring).subtype (smallCoeff w x)) < 1
    rw [smallCoeff_coe w h]
    exact h
  · simp [smallCoeff, h]

/-- Integral normalized linear factor. -/
def linearFactor (c b d : K) : Polynomial ↥O :=
  1 + C (smallCoeff w (b/(c-d))) * X

/-- Coefficientwise reduction of the normalized linear factor. -/
theorem linearFactor_reduction (c b d : K) :
    (linearFactor w c b d).map red = 1 := by
  simp [linearFactor, smallCoeff_reduction]

/-- Its image in the fraction field under the strict inequality. -/
theorem linearFactor_map (c b d : K) (h : w b < w (c-d)) :
    (linearFactor w c b d).map (w.valuationSubring).subtype = 1+C (b/(c-d))*X := by
  simp [linearFactor, smallCoeff_coe w (ratio_small w h)]

/-- Actual normalized product of all linear factors in the index set. -/
def integralG (s : Finset ℕ) (f : ℕ → K) (c b : K) : Polynomial ↥O :=
  ∏ i ∈ s, linearFactor w c b (f i)

/-- The entire integral product reduces to the constant polynomial one. -/
theorem integralG_reduction (s : Finset ℕ) (f : ℕ → K) (c b : K) :
    (integralG w s f c b).map red = 1 := by
  unfold integralG
  rw [Polynomial.map_prod]
  simp [linearFactor_reduction]

/-- Polynomial normalization of one affine factor, without division by a polynomial. -/
theorem affine_linear (c b d : K) (h : w b < w (c-d)) :
    (X-C d).comp (C c+C b*X) = C (c-d)*(linearFactor w c b d).map (w.valuationSubring).subtype := by
  have hn : c-d ≠ 0 := by
    intro he
    rw [he, map_zero] at h
    exact (not_lt_of_ge zero_le) h
  rw [linearFactor_map w c b d h, sub_comp, X_comp, C_comp]
  have hb : (c-d)*(b/(c-d)) = b := by field_simp
  have hc := congrArg (fun x : K => (C x : K[X])) hb
  rw [map_mul C] at hc
  calc
    C c+C b*X-C d = C (c-d)+C b*X := by rw [map_sub]; ring
    _ = C (c-d)+(C (c-d)*C (b/(c-d)))*X := by rw [hc]
    _ = C (c-d)*(1+C (b/(c-d))*X) := by ring

/-- Exact polynomial normalization of the verified product G. -/
theorem G_comp (s : Finset ℕ) (f : ℕ → K) (c b : K)
    (h : ∀ i ∈ s, w b < w (c-f i)) :
    (Module28.G s f).comp (C c+C b*X) =
      C ((Module28.G s f).eval c)*(integralG w s f c b).map (w.valuationSubring).subtype := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Module28.G, integralG]
  | @insert i s hi ih =>
    have hhead := h i (Finset.mem_insert_self i s)
    have htail : ∀ j ∈ s, w b < w (c-f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hg : Module28.G (insert i s) f = (X-C (f i))*Module28.G s f := by
      simp [Module28.G, Finset.prod_insert hi]
    have hr : integralG w (insert i s) f c b =
        linearFactor w c b (f i)*integralG w s f c b := by
      simp [integralG, Finset.prod_insert hi]
    rw [hg, hr, mul_comp, affine_linear w c b (f i) hhead, ih htail,
      eval_mul, eval_sub, eval_X, eval_C, map_mul C, Polynomial.map_mul]
    ring

/-- Removing one centre gives its actual complementary quadratic factor. -/
theorem erase_quadratic_factor (s : Finset ℕ) (f : ℕ → K) (e : K)
    (i : ℕ) (hi : i ∈ s) :
    (X-C e)*(Module28.G s f)^2 =
      (X-C (f i))^2*((X-C e)*(Module28.G (s.erase i) f)^2) := by
  classical
  have hg : Module28.G s f = (X-C (f i))*Module28.G (s.erase i) f := by
    have hs : insert i (s.erase i) = s := Finset.insert_erase hi
    calc
      Module28.G s f = Module28.G (insert i (s.erase i)) f := congrArg (fun t => Module28.G t f) hs.symm
      _ = _ := by
        unfold Module28.G
        rw [Finset.prod_insert (Finset.notMem_erase i s)]
  rw [hg]
  ring

/-- The normalized complementary quadratic factor, including the simple endpoint. -/
def integralH (s : Finset ℕ) (f : ℕ → K) (e c b : K) : Polynomial ↥O :=
  linearFactor w c b e*(integralG w s f c b)^2

/-- Its reduction is the constant polynomial one. -/
theorem integralH_reduction (s : Finset ℕ) (f : ℕ → K) (e c b : K) :
    (integralH w s f e c b).map red = 1 := by
  simp [integralH, linearFactor_reduction, integralG_reduction]

/-- Exact affine substitution for the complementary quadratic factor. -/
theorem H_comp (s : Finset ℕ) (f : ℕ → K) (e c b : K)
    (he : w b < w (c-e)) (h : ∀ i ∈ s, w b < w (c-f i)) :
    let H : K[X] := (X-C e)*(Module28.G s f)^2
    H.comp (C c+C b*X) = C (H.eval c)*(integralH w s f e c b).map (w.valuationSubring).subtype := by
  dsimp only
  rw [mul_comp, pow_comp, affine_linear w c b e he, G_comp w s f c b h]
  simp only [integralH, Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_sub, eval_X, eval_C, eval_pow, map_mul, map_pow]
  ring

/-- The actual rescaled twin polynomial over the valuation ring. -/
def twinPoly (s : Finset ℕ) (f : ℕ → K) (e c b : K) : Polynomial ↥O :=
  X^2*integralH w s f e c b-1

/-- Its coefficientwise reduction is X^2-1. -/
theorem twinPoly_reduction (s : Finset ℕ) (f : ℕ → K) (e c b : K) :
    (twinPoly w s f e c b).map red = X^2-1 := by
  simp [twinPoly, integralH_reduction]

/-- Exact un-divided twin rescaling for either signed cusp perturbation d. -/
theorem twinPoly_identity (s : Finset ℕ) (f : ℕ → K) (e c b d : K)
    (he : w b < w (c-e)) (h : ∀ i ∈ s, w b < w (c-f i))
    (P : K[X]) (hP : P = (X-C c)^2*((X-C e)*(Module28.G s f)^2))
    (hb : b^2*((X-C e)*(Module28.G s f)^2).eval c = d) :
    (P-C d).comp (C c+C b*X) = C d*(twinPoly w s f e c b).map (w.valuationSubring).subtype := by
  rw [hP, sub_comp, C_comp, mul_comp, pow_comp, sub_comp, X_comp, C_comp,
    H_comp w s f e c b he h]
  have hd := congrArg (fun x : K => (C x : K[X])) hb
  rw [map_mul C, map_pow C] at hd
  simp only [twinPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rw [← hd]
  ring

/-- The normalized simple-root polynomial over the valuation ring. -/
def simplePoly (s : Finset ℕ) (f : ℕ → K) (e g : K) : Polynomial ↥O :=
  X*(integralG w s f e g)^2-1

/-- Its coefficientwise reduction is X-1. -/
theorem simplePoly_reduction (s : Finset ℕ) (f : ℕ → K) (e g : K) :
    (simplePoly w s f e g).map red = X-1 := by
  simp [simplePoly, integralG_reduction]

/-- Exact rescaling for the simple endpoint. -/
theorem simplePoly_identity (s : Finset ℕ) (f : ℕ → K) (e g d : K)
    (h : ∀ i ∈ s, w g < w (e-f i)) (P : K[X])
    (hP : P = (X-C e)*(Module28.G s f)^2)
    (hg : g*((Module28.G s f).eval e)^2 = d) :
    (P-C d).comp (C e+C g*X) = C d*(simplePoly w s f e g).map (w.valuationSubring).subtype := by
  rw [hP, sub_comp, C_comp, mul_comp, sub_comp, X_comp, C_comp, pow_comp,
    G_comp w s f e g h]
  have hd := congrArg (fun x : K => (C x : K[X])) hg
  rw [map_mul C, map_pow C] at hd
  simp only [simplePoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rw [← hd]
  ring

/-- The actual residue ring has nonzero two at an odd normalizing prime. -/
theorem residue_two_ne_zero (p : ℕ) (hodd : Odd p)
    (hpval : WithZero.log (w (p : K)) ≠ 0) :
    (2 : ↥O ⧸ M) ≠ 0 := by
  intro h
  have hz : red (2 : ↥O) = 0 :=
    (map_natCast (Ideal.Quotient.mk M) 2).trans h
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hv := (Valuation.mem_maximalIdeal_iff K w).mp hm
  change w ((w.valuationSubring).subtype (2 : ↥O)) < 1 at hv
  have hc : (w.valuationSubring).subtype (2 : ↥O) = (2 : K) :=
    map_natCast (w.valuationSubring).subtype 2
  rw [hc, Module27.two_value_one w p hodd hpval] at hv
  exact (lt_irrefl _) hv

/-- Simplicity of the two reduced roots in any residue ring where 2 is nonzero. -/
theorem reduced_twin_simple {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    (X^2-1 : R[X]).eval 1 = 0 ∧ (X^2-1 : R[X]).eval (-1) = 0 ∧
    (derivative (X^2-1 : R[X])).eval 1 ≠ 0 ∧
    (derivative (X^2-1 : R[X])).eval (-1) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · have hd : derivative (X^2-1 : R[X]) = X+X := by
      simp [pow_two, derivative_mul]
    rw [hd, eval_add, eval_X, show (1 : R)+1 = 2 by ring]
    exact h2
  · have hd : derivative (X^2-1 : R[X]) = X+X := by
      simp [pow_two, derivative_mul]
    rw [hd, eval_add, eval_X, show (-1 : R)+(-1) = -2 by ring]
    exact neg_ne_zero.mpr h2

/-- The simple reduced root has derivative one. -/
theorem reduced_simple_root {R : Type*} [CommRing R] [Nontrivial R] :
    (X-1 : R[X]).eval 1 = 0 ∧ (derivative (X-1 : R[X])).eval 1 ≠ 0 := by
  simp


/-- Cusp zero: the integral simple polynomial is tied to the actual Dickson polynomial. -/
theorem negative_simple_rescale [CharZero K] {z : K} {N : ℕ}
    (hz : IsPrimitiveRoot z N) (hodd : Odd N) (g d : K)
    (h : ∀ i ∈ Finset.range (N/2), w g < w ((-2 : K)-Module25.centreMinus z (i+1)))
    (hg : g*(N : K)^2 = d) :
    (Module26.D K N+C 2-C d).comp (C (-2)+C g*X) =
      C d*(simplePoly w (Finset.range (N/2)) (fun i => Module25.centreMinus z (i+1)) (-2) g).map (w.valuationSubring).subtype := by
  apply simplePoly_identity w _ _ _ _ _ h (Module26.D K N+C 2)
  · simpa only [map_neg, sub_neg_eq_add] using Module28.D_plus_factor hz hodd
  · rw [Module28.G_minus_value_square hz hodd]
    exact hg

/-- Cusp one: use the signed perturbation d=-4(1-xi). -/
theorem positive_simple_rescale [CharZero K] {z : K} {N : ℕ}
    (hz : IsPrimitiveRoot z N) (hodd : Odd N) (g d : K)
    (h : ∀ i ∈ Finset.range (N/2), w g < w ((2 : K)-Module25.centrePlus z (i+1)))
    (hg : g*(N : K)^2 = d) :
    (Module26.D K N-C 2-C d).comp (C 2+C g*X) =
      C d*(simplePoly w (Finset.range (N/2)) (fun i => Module25.centrePlus z (i+1)) 2 g).map (w.valuationSubring).subtype := by
  apply simplePoly_identity w _ _ _ _ _ h (Module26.D K N-C 2) (Module28.D_minus_factor hz hodd)
  rw [Module28.G_plus_value_square hz hodd]
  exact hg

/-- Cusp zero: the double factor with all other centres retained. -/
theorem negative_twin_factor [CharZero K] {z : K} {N i : ℕ}
    (hz : IsPrimitiveRoot z N) (hodd : Odd N) (hi : i ∈ Finset.range (N/2)) :
    Module26.D K N+C 2 =
      (X-C (Module25.centreMinus z (i+1)))^2 *
        ((X-C (-2))*(Module28.G ((Finset.range (N/2)).erase i)
          (fun j => Module25.centreMinus z (j+1)))^2) := by
  rw [Module28.D_plus_factor hz hodd]
  simpa only [map_neg, sub_neg_eq_add] using
    erase_quadratic_factor (Finset.range (N/2)) (fun j => Module25.centreMinus z (j+1)) (-2) i hi

/-- Cusp one: the complementary double factor at a positive centre. -/
theorem positive_twin_factor [CharZero K] {z : K} {N i : ℕ}
    (hz : IsPrimitiveRoot z N) (hodd : Odd N) (hi : i ∈ Finset.range (N/2)) :
    Module26.D K N-C 2 =
      (X-C (Module25.centrePlus z (i+1)))^2 *
        ((X-C 2)*(Module28.G ((Finset.range (N/2)).erase i)
          (fun j => Module25.centrePlus z (j+1)))^2) := by
  rw [Module28.D_minus_factor hz hodd]
  exact erase_quadratic_factor (Finset.range (N/2)) (fun j => Module25.centrePlus z (j+1)) 2 i hi

end
end PaperIIClean.Module29

#print axioms PaperIIClean.Module29.ratio_small
#print axioms PaperIIClean.Module29.smallCoeff
#print axioms PaperIIClean.Module29.smallCoeff_coe
#print axioms PaperIIClean.Module29.smallCoeff_reduction
#print axioms PaperIIClean.Module29.linearFactor
#print axioms PaperIIClean.Module29.linearFactor_reduction
#print axioms PaperIIClean.Module29.linearFactor_map
#print axioms PaperIIClean.Module29.integralG
#print axioms PaperIIClean.Module29.integralG_reduction
#print axioms PaperIIClean.Module29.affine_linear
#print axioms PaperIIClean.Module29.G_comp
#print axioms PaperIIClean.Module29.erase_quadratic_factor
#print axioms PaperIIClean.Module29.integralH
#print axioms PaperIIClean.Module29.integralH_reduction
#print axioms PaperIIClean.Module29.H_comp
#print axioms PaperIIClean.Module29.twinPoly
#print axioms PaperIIClean.Module29.twinPoly_reduction
#print axioms PaperIIClean.Module29.twinPoly_identity
#print axioms PaperIIClean.Module29.simplePoly
#print axioms PaperIIClean.Module29.simplePoly_reduction
#print axioms PaperIIClean.Module29.simplePoly_identity
#print axioms PaperIIClean.Module29.residue_two_ne_zero
#print axioms PaperIIClean.Module29.reduced_twin_simple
#print axioms PaperIIClean.Module29.reduced_simple_root
#print axioms PaperIIClean.Module29.negative_simple_rescale
#print axioms PaperIIClean.Module29.positive_simple_rescale
#print axioms PaperIIClean.Module29.negative_twin_factor
#print axioms PaperIIClean.Module29.positive_twin_factor
