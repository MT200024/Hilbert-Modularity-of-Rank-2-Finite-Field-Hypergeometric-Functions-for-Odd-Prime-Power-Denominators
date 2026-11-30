import PaperIIClean.CuspHenselLifting
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic

/-! Paper II: assembly of the actual signed Dickson root families. All depth
inequalities are derived from the manuscript's cusp bound. The finite algebraic
scale extension is constructed separately; compatibility with a complete
valuation extending the base valuation is not claimed here. -/
namespace PaperIIClean.Module31
open Polynomial WithZero
open scoped BigOperators
noncomputable section

section Scales
variable {K : Type*} [Field K]

/-- A single polynomial whose splitting field contains all prescribed square roots. -/
def scalePolynomial {m : ℕ} (q : Fin m → K) : K[X] :=
  ∏ i : Fin m, (X^2-C (q i))

theorem scaleQuadratic_monic (x : K) : (X^2-C x : K[X]).Monic := by
  have hm : (X^2 : K[X]).Monic := monic_X.pow 2
  have hd : (C x).natDegree < (X^2 : K[X]).natDegree := by simp
  exact (Module28.monic_sub_lower _ _ hm hd).1

theorem scalePolynomial_monic {m : ℕ} (q : Fin m → K) : (scalePolynomial q).Monic := by
  classical
  unfold scalePolynomial
  have h : ∀ s : Finset (Fin m), (∏ i ∈ s, (X^2-C (q i) : K[X])).Monic := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (scaleQuadratic_monic (q i)).mul ih
  exact h Finset.univ

theorem scaleExtension_finite {m : ℕ} (q : Fin m → K) :
    FiniteDimensional K (scalePolynomial q).SplittingField := inferInstance

/-- All squares are solved simultaneously, in one actual finite algebraic extension. -/
theorem scaleExtension_roots {m : ℕ} (q : Fin m → K) :
    ∃ b : Fin m → (scalePolynomial q).SplittingField,
      ∀ i, (b i)^2 = algebraMap K (scalePolynomial q).SplittingField (q i) := by
  classical
  let P := scalePolynomial q
  let L := P.SplittingField
  let f := algebraMap K L
  have hP : (P.map f).Monic := (scalePolynomial_monic q).map f
  have hs : (P.map f).Splits := Polynomial.SplittingField.splits P
  have h : ∀ i : Fin m, ∃ t : L, t^2 = f (q i) := by
    intro i
    have hd : (X^2-C (q i) : K[X]) ∣ P := by
      change (X^2-C (q i) : K[X]) ∣ ∏ j : Fin m, (X^2-C (q j))
      exact Finset.dvd_prod_of_mem (fun j : Fin m => (X^2-C (q j) : K[X])) (Finset.mem_univ i)
    have hd' : (X^2-C (f (q i)) : L[X]) ∣ P.map f := by
      obtain ⟨g,hg⟩ := hd
      refine ⟨g.map f, ?_⟩
      have hm := congrArg (fun h : K[X] => h.map f) hg
      simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C] using hm
    have hsp : (X^2-C (f (q i)) : L[X]).Splits := hs.of_dvd hP.ne_zero hd'
    have hdeg : (X^2-C (f (q i)) : L[X]).degree ≠ 0 := by
      have hn : (X^2-C (f (q i)) : L[X]).natDegree = 2 := by
        have hh : (C (f (q i))).natDegree < (X^2 : L[X]).natDegree := by simp
        rw [(Module28.monic_sub_lower _ _ (monic_X.pow 2) hh).2]
        simp
      rw [degree_eq_natDegree (scaleQuadratic_monic (f (q i))).ne_zero, hn]
      norm_num
    obtain ⟨t,ht⟩ := hsp.exists_eval_eq_zero hdeg
    refine ⟨t, ?_⟩
    exact sub_eq_zero.mp (show t^2-f (q i)=0 by simpa using ht)
  choose b hb using h
  exact ⟨b,hb⟩
end Scales

section Signed
variable {K : Type*} [Field K]

/-- false = cusp zero, true = cusp one. -/
def endpoint (K : Type*) [Field K] (s : Bool) : K := if s then 2 else -2

def centre (s : Bool) (z : K) : ℕ → K :=
  if s then (fun i => Module25.centrePlus z (i+1))
  else (fun i => Module25.centreMinus z (i+1))

def cuspBase (K : Type*) [Field K] (N : ℕ) (s : Bool) : K[X] :=
  Module26.D K N-C (endpoint K s)

def cuspPolynomial (N : ℕ) (s : Bool) (d : K) : K[X] := cuspBase K N s-C d

def complementary (N : ℕ) (s : Bool) (z : K) (i : ℕ) : K[X] :=
  (X-C (endpoint K s))*(Module28.G ((Finset.range (N/2)).erase i) (centre s z))^2

theorem cusp_factor [CharZero K] {N i : ℕ} {z : K} (hz : IsPrimitiveRoot z N) (ho : Odd N)
    (hi : i ∈ Finset.range (N/2)) (s : Bool) :
    cuspBase K N s = (X-C (centre s z i))^2*complementary N s z i := by
  cases s
  · simpa [cuspBase,endpoint,centre,complementary] using Module29.negative_twin_factor hz ho hi
  · simpa [cuspBase,endpoint,centre,complementary] using Module29.positive_twin_factor hz ho hi

theorem cusp_simple_factor [CharZero K] {N : ℕ} {z : K} (hz : IsPrimitiveRoot z N) (ho : Odd N) (s : Bool) :
    cuspBase K N s = (X-C (endpoint K s))*(Module28.G (Finset.range (N/2)) (centre s z))^2 := by
  cases s
  · simpa [cuspBase,endpoint,centre] using Module28.D_plus_factor hz ho
  · simpa [cuspBase,endpoint,centre] using Module28.D_minus_factor hz ho

theorem cusp_simple_coefficient [CharZero K] {N : ℕ} {z : K} (hz : IsPrimitiveRoot z N) (ho : Odd N) (s : Bool) :
    ((Module28.G (Finset.range (N/2)) (centre s z)).eval (endpoint K s))^2 = (N : K)^2 := by
  cases s
  · simpa [endpoint,centre] using Module28.G_minus_value_square hz ho
  · simpa [endpoint,centre] using Module28.G_plus_value_square hz ho

theorem cusp_degree (N : ℕ) (hN : 0 < N) (s : Bool) (d : K) :
    (cuspPolynomial N s d).Monic ∧ (cuspPolynomial N s d).natDegree = N := by
  have h : cuspPolynomial N s d = Module26.D K N-C (endpoint K s+d) := by
    unfold cuspPolynomial cuspBase
    rw [map_add]
    ring
  rw [h]
  exact Module28.shifted_D K hN _

theorem centre_ne_endpoint {N i : ℕ} {z : K} (hz : IsPrimitiveRoot z N) (ho : Odd N)
    (hi : i ∈ Finset.range (N/2)) (s : Bool) : centre s z i ≠ endpoint K s := by
  obtain ⟨hj,hh⟩ := Module28.half_index ho hi
  have h := (Module28.centre_not_endpoint hz hj hh).1
  cases s
  · intro hneg
    apply h
    exact neg_injective (show -Module25.centrePlus z (i+1) = -(2 : K) from hneg)
  · exact h

theorem centres_ne {N i j : ℕ} {z : K} (hz : IsPrimitiveRoot z N) (ho : Odd N)
    (hi : i ∈ Finset.range (N/2)) (hj : j ∈ Finset.range (N/2)) (hij : i ≠ j) (s : Bool) :
    centre s z i ≠ centre s z j := by
  obtain ⟨hi0,hi1⟩ := Module28.half_index ho hi
  obtain ⟨_,hj1⟩ := Module28.half_index ho hj
  have h := Module25.indexed_centres_distinct hz hi0 hi1 hj1 (show i+1 ≠ j+1 by omega)
  cases s
  · intro he
    exact h (neg_injective (show -Module25.centrePlus z (i+1) = -Module25.centrePlus z (j+1) from he))
  · exact h
/-- The complementary quadratic coefficient is nonzero, before any valuation is chosen. -/
theorem complementary_ne_zero [CharZero K] {N i : ℕ} {z : K}
    (hz : IsPrimitiveRoot z N) (ho : Odd N) (hi : i ∈ Finset.range (N/2)) (s : Bool) :
    (complementary N s z i).eval (centre s z i) ≠ 0 := by
  obtain ⟨hj,hh⟩ := Module28.half_index ho hi
  have hN : (N : K) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  cases s
  · obtain ⟨J,hJ,hc⟩ := Module26.negative_centre_factor hz ho hj hh
    have he := Module27.factor_value_unique _ _ J _ (Module29.negative_twin_factor hz ho hi) hJ
    intro h
    have h' : ((X-C (-2))*(Module28.G ((Finset.range (N/2)).erase i)
        (fun j => Module25.centreMinus z (j+1)))^2).eval (Module25.centreMinus z (i+1)) = 0 := h
    rw [h'] at he
    rw [← he,zero_mul] at hc
    exact (neg_ne_zero.mpr (pow_ne_zero 2 hN)) hc.symm
  · obtain ⟨J,hJ,hc⟩ := Module26.positive_centre_factor hz hj hh
    have he := Module27.factor_value_unique _ _ J _ (Module29.positive_twin_factor hz ho hi) hJ
    intro h
    have h' : ((X-C 2)*(Module28.G ((Finset.range (N/2)).erase i)
        (fun j => Module25.centrePlus z (j+1)))^2).eval (Module25.centrePlus z (i+1)) = 0 := h
    rw [h'] at he
    rw [← he,zero_mul] at hc
    exact (pow_ne_zero 2 hN) hc.symm

section Transport
variable {L : Type*} [Field L]

theorem endpoint_map (f : K →+* L) (s : Bool) : f (endpoint K s) = endpoint L s := by
  have h : f (2 : K) = (2 : L) := map_natCast f 2
  cases s <;> simp [endpoint,h]

theorem centre_map (f : K →+* L) (s : Bool) (z : K) (i : ℕ) :
    f (centre s z i) = centre s (f z) i := by
  cases s <;> simp [centre,Module25.centreMinus,Module25.centrePlus]

theorem complementary_map (f : K →+* L) (N : ℕ) (s : Bool) (z : K) (i : ℕ) :
    (complementary N s z i).map f = complementary N s (f z) i := by
  unfold complementary
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,endpoint_map]
  unfold Module28.G
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,centre_map]

theorem complementary_eval_map (f : K →+* L) (N : ℕ) (s : Bool) (z : K) (i : ℕ) :
    f ((complementary N s z i).eval (centre s z i)) =
      (complementary N s (f z) i).eval (centre s (f z) i) := by
  rw [← complementary_map f N s z i,← centre_map f s z i,
    ← Polynomial.eval₂_eq_eval_map,Polynomial.eval₂_at_apply]
end Transport

/-- The finite scale extension is tailored to the actual Dickson coefficients. -/
abbrev cuspScalePolynomial (N : ℕ) (s : Bool) (z d : K) : K[X] :=
  scalePolynomial (fun i : Fin (N/2) => d/(complementary N s z i.val).eval (centre s z i.val))

theorem cuspScaleExtension_finite (N : ℕ) (s : Bool) (z d : K) :
    FiniteDimensional K (cuspScalePolynomial N s z d).SplittingField := inferInstance

theorem cuspScaleExtension_equations [CharZero K] {N : ℕ} {z : K} (hz : IsPrimitiveRoot z N)
    (ho : Odd N) (s : Bool) (d : K) :
    let L := (cuspScalePolynomial N s z d).SplittingField
    ∃ b : Fin (N/2) → L, ∀ i,
      (b i)^2*algebraMap K L ((complementary N s z i.val).eval (centre s z i.val)) = algebraMap K L d := by
  dsimp only
  obtain ⟨b,hb⟩ := scaleExtension_roots
    (fun i : Fin (N/2) => d/(complementary N s z i.val).eval (centre s z i.val))
  refine ⟨b,?_⟩
  intro i
  let f := algebraMap K (cuspScalePolynomial N s z d).SplittingField
  let h := (complementary N s z i.val).eval (centre s z i.val)
  change (b i)^2 * f h = f d
  have hsq : (b i)^2 = f (d/h) := hb i
  calc
    (b i)^2 * f h = f (d/h) * f h := congrArg (fun x => x * f h) hsq
    _ = f ((d/h)*h) := (map_mul f _ _).symm
    _ = f d := congrArg f (div_mul_cancel₀ d
      (complementary_ne_zero hz ho (Finset.mem_range.mpr i.isLt) s))

/-- The square-scale equations hold for the actual signed centres and
complementary polynomials after transport to the common splitting field. -/
theorem cuspScaleExtension_actual [CharZero K] {N : ℕ} {z : K} (hz : IsPrimitiveRoot z N)
    (ho : Odd N) (s : Bool) (d : K) :
    let L := (cuspScalePolynomial N s z d).SplittingField
    let f := algebraMap K L
    ∃ b : Fin (N/2) → L, ∀ i,
      (b i)^2*(complementary N s (f z) i.val).eval (centre s (f z) i.val) = f d := by
  dsimp only
  obtain ⟨b,hb⟩ := cuspScaleExtension_equations hz ho s d
  refine ⟨b,?_⟩
  intro i
  rw [← complementary_eval_map (algebraMap K (cuspScalePolynomial N s z d).SplittingField) N s z i.val]
  exact hb i

end Signed

section Values
variable {K : Type*} [Field K]
variable (w : Valuation K ℤᵐ⁰) (p : ℕ)
local notation "v" => Module25.vnorm w p
local notation "B" => (2/((p : ℚ)-1))
local notation "O" => w.valuationSubring
local notation "M" => IsLocalRing.maximalIdeal ↥O

def centreDepth (z : K) (i : ℕ) : ℚ := 2*v (1-z^(i+1))

theorem norm_sub_swap (x y : K) : v (x-y) = v (y-x) := by
  rw [show x-y = -(y-x) by ring]
  exact Module24.normalized_neg w p _

theorem offset_data [Fact (Nat.Prime p)] (a : ℕ) {z : K} (hz : IsPrimitiveRoot z (p^a)) (ho : Odd (p^a))
    {i : ℕ} (hi : i ∈ Finset.range (p^a/2)) (hpv : WithZero.log (w (p : K)) ≠ 0) (s : Bool) :
    v (centre s z i-endpoint K s) = centreDepth w p z i ∧
      0 < centreDepth w p z i ∧ centreDepth w p z i ≤ B := by
  obtain ⟨hj,hh⟩ := Module28.half_index ho hi
  have h := Module25.indexed_offsets_exact w p hz hj hh
  have hb := Module25.indexed_offset_bound w p a hz hj hh hpv
  rw [h.1] at hb
  refine ⟨?_,hb.1,hb.2⟩
  cases s
  · simpa [centre,endpoint,centreDepth] using h.1
  · simpa [centre,endpoint,centreDepth] using h.2

theorem centre_distance_bound [Fact (Nat.Prime p)] (a : ℕ) {z : K} (hz : IsPrimitiveRoot z (p^a)) (ho : Odd (p^a))
    {i j : ℕ} (hi : i ∈ Finset.range (p^a/2)) (hj : j ∈ Finset.range (p^a/2))
    (hij : i ≠ j) (hpv : WithZero.log (w (p : K)) ≠ 0) (s : Bool) :
    v (centre s z i-centre s z j) ≤ B := by
  obtain ⟨hi0,hi1⟩ := Module28.half_index ho hi
  obtain ⟨hj0,hj1⟩ := Module28.half_index ho hj
  have hp : v (Module25.centrePlus z (i+1)-Module25.centrePlus z (j+1)) ≤ B := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [norm_sub_swap w p]
      exact Module25.indexed_distance_bound w p a hz hi0 (by omega) hj1 hpv
    · exact Module25.indexed_distance_bound w p a hz hj0 (by omega) hi1 hpv
  cases s
  · change v (Module25.centreMinus z (i+1)-Module25.centreMinus z (j+1)) ≤ B
    rw [Module25.signed_distance_eq w p z (j+1) (i+1)]
    exact hp
  · exact hp

theorem complementary_order [Fact (Nat.Prime p)] [CharZero K] (a : ℕ) {z : K} (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    {i : ℕ} (hi : i ∈ Finset.range (p^a/2)) (hpv : WithZero.log (w (p : K)) ≠ 0) (s : Bool) :
    v ((complementary (p^a) s z i).eval (centre s z i)) = 2*(a : ℚ)-centreDepth w p z i := by
  obtain ⟨hj,hh⟩ := Module28.half_index (ho.pow : Odd (p^a)) hi
  cases s
  · have h := Module27.negative_factor_order w p a ho hz hj hh hpv _
      (Module29.negative_twin_factor hz (ho.pow : Odd (p^a)) hi)
    simpa [complementary,centre,endpoint,centreDepth] using h
  · have h := Module27.positive_factor_order w p a ho hz hj hh hpv _
      (Module29.positive_twin_factor hz (ho.pow : Odd (p^a)) hi)
    simpa [complementary,centre,endpoint,centreDepth] using h

theorem bound_positive [Fact (Nat.Prime p)] : 0 < B := by
  have hp : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  apply div_pos (by norm_num)
  linarith

theorem deep_general (a : ℕ) (k : ℚ) (hp : 5 ≤ p) (hk : 2*(a : ℚ)+1 ≤ k) :
    2*B ≤ k-2*(a : ℚ) := by
  have hpq : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hpos : 0 < (p : ℚ)-1 := by linarith
  have hb : B ≤ 1/2 := by
    apply (div_le_iff₀ hpos).2
    linarith
  linarith

theorem deep_ternary (a : ℕ) (k : ℚ) (hk : 2*(a : ℚ)+2 ≤ k) :
    2*(2/((3 : ℚ)-1)) ≤ k-2*(a : ℚ) := by norm_num; linarith

/-- Convert equality of actual multiplicative values into equality of orders. -/
theorem norm_eq_of_value {x y : K} (h : w x = w y) : v x = v y := by
  unfold Module25.vnorm
  rw [h]

/-- Bundled version of lem:center-bounds: both offsets and their exact
value, and both signs of the distance formula in the ordered half-range. -/
theorem centre_bounds_manuscript [Fact (Nat.Prime p)] (a : ℕ) {z : K}
    (hz : IsPrimitiveRoot z (p^a)) (hpv : WithZero.log (w (p : K)) ≠ 0) :
    (∀ j : ℕ, 0 < j → 2*j < p^a →
      v (Module25.centreMinus z j+2) = 2*v (1-z^j) ∧
      v (Module25.centrePlus z j-2) = 2*v (1-z^j) ∧
      0 < 2*v (1-z^j) ∧ 2*v (1-z^j) ≤ B) ∧
    (∀ j k : ℕ, 0 < j → j < k → 2*k < p^a →
      v (Module25.centreMinus z k-Module25.centreMinus z j) = v (1-z^(k-j))+v (1-z^(j+k)) ∧
      v (Module25.centrePlus z k-Module25.centrePlus z j) = v (1-z^(k-j))+v (1-z^(j+k)) ∧
      v (Module25.centreMinus z k-Module25.centreMinus z j) ≤ B ∧
      v (Module25.centrePlus z k-Module25.centrePlus z j) ≤ B) := by
  constructor
  · intro j hj hh
    have h := Module25.indexed_offsets_exact w p hz hj hh
    have hb := Module25.indexed_offset_bound w p a hz hj hh hpv
    rw [h.1] at hb
    exact ⟨h.1,h.2,hb.1,hb.2⟩
  · intro j k hj hjk hk
    have he := Module25.indexed_distance_exact w p hz hj hjk hk
    have hb := Module25.indexed_distance_bound w p a hz hj hjk hk hpv
    rw [Module25.signed_distance_eq w p z j k]
    exact ⟨he,he,hb,hb⟩

/-- Bundled version of lem:quadratic-coeff for arbitrary complementary
polynomials in the actual two Dickson factorizations. -/
theorem quadratic_coeff_manuscript [Fact (Nat.Prime p)] [CharZero K] (a : ℕ) {z : K}
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hpv : WithZero.log (w (p : K)) ≠ 0)
    (j : ℕ) (hj : 0 < j) (hh : 2*j < p^a) (Hminus Hplus : K[X])
    (hm : Module26.D K (p^a)+C 2 = (X-C (Module25.centreMinus z j))^2*Hminus)
    (hp : Module26.D K (p^a)-C 2 = (X-C (Module25.centrePlus z j))^2*Hplus) :
    v (Hminus.eval (Module25.centreMinus z j)) = 2*(a : ℚ)-2*v (1-z^j) ∧
    v (Hplus.eval (Module25.centrePlus z j)) = 2*(a : ℚ)-2*v (1-z^j) :=
  ⟨Module27.negative_factor_order w p a ho hz hj hh hpv Hminus hm,
    Module27.positive_factor_order w p a ho hz hj hh hpv Hplus hp⟩

/-- All the scale inequalities, not additional assumptions, follow from the cusp bound. -/
theorem twin_scale_data [Fact (Nat.Prime p)] [CharZero K] (a : ℕ) {z : K} (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    {i : ℕ} (hi : i ∈ Finset.range (p^a/2)) (s : Bool) (b d : K) (hd : d ≠ 0)
    (hpv : WithZero.log (w (p : K)) ≠ 0) (hk : 2*B ≤ v d-2*(a : ℚ))
    (hscale : b^2*(complementary (p^a) s z i).eval (centre s z i) = d) :
    b ≠ 0 ∧ v b = (v d-2*(a : ℚ)+centreDepth w p z i)/2 ∧ B < v b ∧
      w b < w (centre s z i-endpoint K s) ∧
      ∀ j ∈ (Finset.range (p^a/2)).erase i, w b < w (centre s z i-centre s z j) := by
  have hb : b ≠ 0 := by intro h; apply hd; rw [←hscale,h]; simp
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hn : Odd (p^a) := ho.pow
  have he := offset_data w p a hz hn hi hpv s
  have horder := Module30.twin_scale_depth w p a b _ d hd hscale _
    (complementary_order w p a hz ho hi hpv s)
  have hdeep : B < v b := by rw [horder]; linarith [he.2.1]
  refine ⟨hb,horder,hdeep,?_,?_⟩
  · apply (Module30.normalized_lt_iff w p hp0 hpv (sub_ne_zero.mpr (centre_ne_endpoint hz hn hi s)) hb).1
    rw [he.1]
    exact he.2.2.trans_lt hdeep
  · intro j hj
    have hji := Finset.mem_erase.mp hj
    apply (Module30.normalized_lt_iff w p hp0 hpv
      (sub_ne_zero.mpr (centres_ne hz hn hi hji.2 hji.1.symm s)) hb).1
    exact (centre_distance_bound w p a hz hn hi hji.2 hji.1.symm hpv s).trans_lt hdeep

/-- The local existence theorem with all separation hypotheses discharged. -/
theorem signed_twin [Fact (Nat.Prime p)] [CharZero K] [IsAdicComplete M ↥O] (a : ℕ)
    {z : K} (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    {i : ℕ} (hi : i ∈ Finset.range (p^a/2)) (s : Bool) (b d : K) (hd : d ≠ 0)
    (hpv : WithZero.log (w (p : K)) ≠ 0) (hk : 2*B ≤ v d-2*(a : ℚ))
    (hscale : b^2*(complementary (p^a) s z i).eval (centre s z i) = d) :
    ∃ x y : K, x ≠ y ∧ (cuspPolynomial (p^a) s d).eval x = 0 ∧
      (cuspPolynomial (p^a) s d).eval y = 0 ∧
      w (x-centre s z i) = w b ∧ w (y-centre s z i) = w b ∧ w (x-y) = w b ∧
      v (x-centre s z i) = (v d-2*(a : ℚ)+centreDepth w p z i)/2 ∧
      v (y-centre s z i) = (v d-2*(a : ℚ)+centreDepth w p z i)/2 ∧
      v (x-y) = (v d-2*(a : ℚ)+centreDepth w p z i)/2 ∧ B < v b ∧
      ∀ t : K, (cuspPolynomial (p^a) s d).eval t = 0 →
        w (t-centre s z i) ≤ w b → t = x ∨ t = y := by
  obtain ⟨hb,horder,hdeep,he,hs⟩ := twin_scale_data w p a hz ho hi s b d hd hpv hk hscale
  obtain ⟨x,y,hxy,hx,hy,hxv,hyv,hpair,hu⟩ := Module30.actual_twin_disc w
    ((Finset.range (p^a/2)).erase i) (centre s z) (endpoint K s) (centre s z i) b d
    hb hd he hs (cuspBase K (p^a) s) (cusp_factor hz (ho.pow : Odd (p^a)) hi s)
    hscale (Module29.residue_two_ne_zero w p ho hpv)
  exact ⟨x,y,hxy,hx,hy,hxv,hyv,hpair,(norm_eq_of_value w p hxv).trans horder,
    (norm_eq_of_value w p hyv).trans horder,(norm_eq_of_value w p hpair).trans horder,hdeep,hu⟩

/-- The exceptional root is constructed with the explicit simple scale. -/
theorem signed_simple [Fact (Nat.Prime p)] [CharZero K] [IsAdicComplete M ↥O] (a : ℕ)
    {z : K} (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (s : Bool) (d : K) (hd : d ≠ 0)
    (hpv : WithZero.log (w (p : K)) ≠ 0) (hk : 2*B ≤ v d-2*(a : ℚ)) :
    ∃ g x : K, g ≠ 0 ∧ (cuspPolynomial (p^a) s d).eval x = 0 ∧
      w (x-endpoint K s) = w g ∧ v (x-endpoint K s) = v d-2*(a : ℚ) ∧
      B < v g ∧ ∀ t : K, (cuspPolynomial (p^a) s d).eval t = 0 →
        w (t-endpoint K s) ≤ w g → t = x := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hn : Odd (p^a) := ho.pow
  obtain ⟨g,hg,hscale,horder⟩ := Module30.simple_scale_depth w p a hpv d hd
  have hdeep : B < v g := by rw [horder]; linarith [bound_positive (p := p)]
  have hs : ∀ i ∈ Finset.range (p^a/2), w g < w (endpoint K s-centre s z i) := by
    intro i hi
    apply (Module30.normalized_lt_iff w p hp0 hpv
      (sub_ne_zero.mpr (centre_ne_endpoint hz hn hi s).symm) hg).1
    rw [norm_sub_swap w p, (offset_data w p a hz hn hi hpv s).1]
    exact (offset_data w p a hz hn hi hpv s).2.2.trans_lt hdeep
  have hsc : g*((Module28.G (Finset.range (p^a/2)) (centre s z)).eval (endpoint K s))^2 = d := by
    rw [cusp_simple_coefficient hz hn s,Nat.cast_pow]
    exact hscale
  obtain ⟨x,hx,hxv,hu⟩ := Module30.actual_simple_disc w _ _ _ g d hg hd hs _
    (cusp_simple_factor hz hn s) hsc
  exact ⟨g,x,hg,hx,hxv,(norm_eq_of_value w p hxv).trans horder,hdeep,hu⟩
end Values

section Assembly
variable {K : Type*} [Field K]

/-- none labels the exceptional root; some (i,b) labels a member of twin i. -/
abbrev RootLabel (m : ℕ) := Option (Fin m × Bool)

def rootBlock {m : ℕ} (i : RootLabel m) : Option (Fin m) := i.map Prod.fst

def blockCentre {m : ℕ} (e : K) (f : Fin m → K) : Option (Fin m) → K
  | none => e
  | some i => f i

def rootAt {m : ℕ} (x : K) (u v : Fin m → K) : RootLabel m → K
  | none => x
  | some (i,b) => if b then u i else v i

omit [Field K] in
theorem label_injective {m : ℕ} (r : RootLabel m → K)
    (hc : ∀ i j, rootBlock i ≠ rootBlock j → r i ≠ r j)
    (ht : ∀ i, r (some (i,true)) ≠ r (some (i,false))) : Function.Injective r := by
  intro i j h
  have hb : rootBlock i = rootBlock j := by
    by_contra hn
    exact hc i j hn h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => simp [rootBlock] at hb
  | some i =>
    cases j with
    | none => simp [rootBlock] at hb
    | some j =>
      rcases i with ⟨i,b⟩
      rcases j with ⟨j,c⟩
      have hij : i = j := by simpa [rootBlock] using hb
      subst j
      cases b <;> cases c
      · rfl
      · exact (ht i h.symm).elim
      · exact (ht i h).elim
      · rfl

/-- The labelled family has precisely 1+2m elements, so every root is labelled. -/
theorem labelled_exhaustion {m : ℕ} (P : K[X]) (hP : P ≠ 0)
    (hd : P.natDegree = 1+2*m) (r : RootLabel m → K) (hinj : Function.Injective r)
    (hr : ∀ i, P.eval (r i) = 0) : ∀ t : K, P.eval t = 0 ↔ ∃ i, r i = t := by
  classical
  let S := (Finset.univ : Finset (RootLabel m)).image r
  have hs : ∀ x ∈ S, P.eval x = 0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hr i
  have hcard : S.card = P.natDegree := by
    rw [hd]
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ]
    simp [RootLabel, Nat.mul_comm, Nat.add_comm]
  intro t
  constructor
  · intro ht
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Module30.root_exhaustion P hP S hs hcard t ht)
    exact ⟨i,hi⟩
  · rintro ⟨i,rfl⟩
    exact hr i
end Assembly

section CompleteFamily
variable {K : Type*} [Field K]
variable (w : Valuation K ℤᵐ⁰) (p : ℕ)
local notation "v" => Module25.vnorm w p
local notation "B" => (2/((p : ℚ)-1))
local notation "O" => w.valuationSubring
local notation "M" => IsLocalRing.maximalIdeal ↥O

/-- Actual centres of the distinct blocks are injectively indexed. -/
theorem blocks_injective (a : ℕ) {z : K} (hz : IsPrimitiveRoot z (p^a))
    (ho : Odd (p^a)) (s : Bool) :
    Function.Injective (blockCentre (endpoint K s) (fun i : Fin (p^a/2) => centre s z i.val)) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact ((centre_ne_endpoint hz ho (Finset.mem_range.mpr j.isLt) s) h.symm).elim
  | some i =>
    cases j with
    | none => exact ((centre_ne_endpoint hz ho (Finset.mem_range.mpr i.isLt) s) h).elim
    | some j =>
      have hij : i.val = j.val := by
        by_contra hn
        exact (centres_ne hz ho (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) hn s) h
      exact congrArg some (Fin.ext hij)

theorem block_distance_bound [Fact (Nat.Prime p)] (a : ℕ) {z : K} (hz : IsPrimitiveRoot z (p^a))
    (ho : Odd (p^a)) (hpv : WithZero.log (w (p : K)) ≠ 0) (s : Bool)
    (i j : Option (Fin (p^a/2))) (hij : i ≠ j) :
    v (blockCentre (endpoint K s) (fun i : Fin (p^a/2) => centre s z i.val) i-
       blockCentre (endpoint K s) (fun i : Fin (p^a/2) => centre s z i.val) j) ≤ B := by
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      change v (endpoint K s-centre s z j.val) ≤ B
      rw [norm_sub_swap w p,(offset_data w p a hz ho (Finset.mem_range.mpr j.isLt) hpv s).1]
      exact (offset_data w p a hz ho (Finset.mem_range.mpr j.isLt) hpv s).2.2
  | some i =>
    cases j with
    | none =>
      change v (centre s z i.val-endpoint K s) ≤ B
      rw [(offset_data w p a hz ho (Finset.mem_range.mpr i.isLt) hpv s).1]
      exact (offset_data w p a hz ho (Finset.mem_range.mpr i.isLt) hpv s).2.2
    | some j =>
      have h : i.val ≠ j.val := by intro he; exact hij (congrArg some (Fin.ext he))
      exact centre_distance_bound w p a hz ho (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) h hpv s

/-- Deep perturbations preserve exact normalized distances, and are distinct. -/
theorem normalized_cross [Fact (Nat.Prime p)] [CharZero K] (hpv : WithZero.log (w (p : K)) ≠ 0) (e f x y : K)
    (hef : e ≠ f) (hx : x ≠ e) (hy : y ≠ f)
    (hxb : v (e-f) < v (x-e)) (hyb : v (e-f) < v (y-f)) :
    x ≠ y ∧ v (x-y) = v (e-f) := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have h1 := (Module30.normalized_lt_iff w p hp0 hpv (sub_ne_zero.mpr hef) (sub_ne_zero.mpr hx)).1 hxb
  have h2 := (Module30.normalized_lt_iff w p hp0 hpv (sub_ne_zero.mpr hef) (sub_ne_zero.mpr hy)).1 hyb
  have he := Module30.cross_distance w e f x y h1 h2
  refine ⟨?_,norm_eq_of_value w p he⟩
  intro h
  rw [h,sub_self,map_zero] at he
  exact (w.ne_zero_iff.mpr (sub_ne_zero.mpr hef)) he.symm

/-- All roots of the perturbed Dickson polynomial, indexed without repetitions.
The structure records the complete local assertions, not merely a root count. -/
structure CuspRootFamily (a : ℕ) (s : Bool) (z d : K) where
  roots : RootLabel (p^a/2) → K
  injective : Function.Injective roots
  exhaust : ∀ t : K, (cuspPolynomial (p^a) s d).eval t = 0 ↔ ∃ l, roots l = t
  displacement_ne : ∀ l, roots l ≠ blockCentre (endpoint K s)
      (fun i : Fin (p^a/2) => centre s z i.val) (rootBlock l)
  deep : ∀ l, B < v (roots l-blockCentre (endpoint K s)
      (fun i : Fin (p^a/2) => centre s z i.val) (rootBlock l))
  twin_depth : ∀ i : Fin (p^a/2), ∀ b : Bool,
      v (roots (some (i,b))-centre s z i.val) = (v d-2*(a : ℚ)+centreDepth w p z i.val)/2
  pair_depth : ∀ i : Fin (p^a/2),
      v (roots (some (i,true))-roots (some (i,false))) = (v d-2*(a : ℚ)+centreDepth w p z i.val)/2
  simple_depth : v (roots none-endpoint K s) = v d-2*(a : ℚ)
  twin_disc : ∀ i : Fin (p^a/2), ∀ t : K, (cuspPolynomial (p^a) s d).eval t = 0 →
      w (t-centre s z i.val) ≤ w (roots (some (i,true))-centre s z i.val) →
      t = roots (some (i,true)) ∨ t = roots (some (i,false))
  simple_disc : ∀ t : K, (cuspPolynomial (p^a) s d).eval t = 0 →
      w (t-endpoint K s) ≤ w (roots none-endpoint K s) → t = roots none
  cross_depth : ∀ l l', rootBlock l ≠ rootBlock l' →
      v (roots l-roots l') = v (blockCentre (endpoint K s)
        (fun i : Fin (p^a/2) => centre s z i.val) (rootBlock l)-blockCentre (endpoint K s)
        (fun i : Fin (p^a/2) => centre s z i.val) (rootBlock l')) ∧ v (roots l-roots l') ≤ B

/-- Main assembly: every scale is used, every strict inequality is proved,
and the N distinct constructed roots exhaust the polynomial. -/
theorem cusp_root_family [Fact (Nat.Prime p)] [CharZero K] [IsAdicComplete M ↥O] (a : ℕ)
    {z : K} (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (s : Bool) (d : K) (hd : d ≠ 0)
    (hpv : WithZero.log (w (p : K)) ≠ 0) (hk : 2*B ≤ v d-2*(a : ℚ))
    (b : Fin (p^a/2) → K)
    (hscale : ∀ i, (b i)^2*(complementary (p^a) s z i.val).eval (centre s z i.val) = d) :
    Nonempty (CuspRootFamily w p a s z d) := by
  classical
  let m := p^a/2
  let Q := cuspPolynomial (p^a) s d
  let c : Option (Fin m) → K := blockCentre (endpoint K s) (fun i => centre s z i.val)
  have hn : Odd (p^a) := ho.pow
  have hN : 0 < p^a := pow_pos (Fact.out : Nat.Prime p).pos _
  obtain ⟨g,x,hg,hx,hxv,hxd,hgd,hxu⟩ := signed_simple w p a hz ho s d hd hpv hk
  have hlocal : ∀ i : Fin m, ∃ u v' : K, u ≠ v' ∧ Q.eval u = 0 ∧ Q.eval v' = 0 ∧
      w (u-centre s z i.val) = w (b i) ∧ w (v'-centre s z i.val) = w (b i) ∧
      w (u-v') = w (b i) ∧
      v (u-centre s z i.val) = (v d-2*(a : ℚ)+centreDepth w p z i.val)/2 ∧
      v (v'-centre s z i.val) = (v d-2*(a : ℚ)+centreDepth w p z i.val)/2 ∧
      v (u-v') = (v d-2*(a : ℚ)+centreDepth w p z i.val)/2 ∧ B < v (b i) ∧
      ∀ t : K, Q.eval t = 0 → w (t-centre s z i.val) ≤ w (b i) → t = u ∨ t = v' := by
    intro i
    exact signed_twin w p a hz ho (Finset.mem_range.mpr i.isLt) s (b i) d hd hpv hk (hscale i)
  choose u t ht using hlocal
  let r : RootLabel m → K := rootAt x u t
  have hbn : ∀ i, b i ≠ 0 := by
    intro i he
    apply hd
    rw [←hscale i,he]
    simp
  have hval : ∀ l : RootLabel m, r l ≠ c (rootBlock l) ∧ B < v (r l-c (rootBlock l)) := by
    intro l
    cases l with
    | none =>
      change x ≠ endpoint K s ∧ B < v (x-endpoint K s)
      refine ⟨?_,?_⟩
      · intro he
        rw [he,sub_self,map_zero] at hxv
        exact (w.ne_zero_iff.mpr hg) hxv.symm
      · rw [norm_eq_of_value w p hxv]
        exact hgd
    | some l =>
      rcases l with ⟨i,b'⟩
      obtain ⟨_hneq,_hu,_ht,huw,htw,_hpair,_hud,_htd,_hpd,hbd,_huniq⟩ := ht i
      cases b'
      · change t i ≠ centre s z i.val ∧ B < v (t i-centre s z i.val)
        refine ⟨?_,?_⟩
        · intro he
          rw [he,sub_self,map_zero] at htw
          exact (w.ne_zero_iff.mpr (hbn i)) htw.symm
        · rw [norm_eq_of_value w p htw]
          exact hbd
      · change u i ≠ centre s z i.val ∧ B < v (u i-centre s z i.val)
        refine ⟨?_,?_⟩
        · intro he
          rw [he,sub_self,map_zero] at huw
          exact (w.ne_zero_iff.mpr (hbn i)) huw.symm
        · rw [norm_eq_of_value w p huw]
          exact hbd
  have hcross : ∀ l l' : RootLabel m, rootBlock l ≠ rootBlock l' →
      r l ≠ r l' ∧ v (r l-r l') = v (c (rootBlock l)-c (rootBlock l')) ∧ v (r l-r l') ≤ B := by
    intro l l' hll
    have hc : c (rootBlock l) ≠ c (rootBlock l') := fun h => hll (blocks_injective (p := p) a hz hn s h)
    have hb := block_distance_bound w p a hz hn hpv s (rootBlock l) (rootBlock l') hll
    obtain ⟨hne,he⟩ := normalized_cross w p hpv _ _ _ _ hc (hval l).1 (hval l').1
      (hb.trans_lt (hval l).2) (hb.trans_lt (hval l').2)
    refine ⟨hne,he,?_⟩
    rw [he]
    exact hb
  have hinj : Function.Injective r := label_injective r (fun l l' h => (hcross l l' h).1)
    (fun i => (ht i).1)
  have hr : ∀ l, Q.eval (r l) = 0 := by
    intro l
    cases l with
    | none => exact hx
    | some l =>
      rcases l with ⟨i,b'⟩
      cases b'
      · exact (ht i).2.2.1
      · exact (ht i).2.1
  have hdegree : Q.natDegree = 1+2*m := by
    change (cuspPolynomial (p^a) s d).natDegree = 1+2*m
    rw [(cusp_degree (p^a) hN s d).2]
    obtain ⟨j,hj⟩ := hn
    dsimp [m]
    omega
  refine ⟨⟨r, hinj,
    labelled_exhaustion Q (cusp_degree (p^a) hN s d).1.ne_zero hdegree r hinj hr,
    (fun l => (hval l).1), (fun l => (hval l).2),
    ?_, ?_, hxd, ?_, ?_, (fun l l' h => (hcross l l' h).2)⟩⟩
  · intro i b'
    obtain ⟨_hneq,_hu,_ht,_huw,_htw,_hpair,hud,htd,_hpd,_hbd,_huniq⟩ := ht i
    cases b'
    · exact htd
    · exact hud
  · intro i
    obtain ⟨_hneq,_hu,_ht,_huw,_htw,_hpair,_hud,_htd,hpd,_hbd,_huniq⟩ := ht i
    exact hpd
  · intro i y hy hdist
    obtain ⟨_hneq,_hu,_ht,huw,_htw,_hpair,_hud,_htd,_hpd,_hbd,huniq⟩ := ht i
    change w (y-centre s z i.val) ≤ w (u i-centre s z i.val) at hdist
    rw [huw] at hdist
    exact huniq y hy hdist
  · intro y hy hdist
    change w (y-endpoint K s) ≤ w (x-endpoint K s) at hdist
    rw [hxv] at hdist
    exact hxu y hy hdist

/-- The fixed branch point is a singleton at cusp zero: every other root
has unit difference from 2. -/
theorem fixed_root_negative [Fact (Nat.Prime p)] [CharZero K] (a : ℕ) {z d : K} (hz : IsPrimitiveRoot z (p^a))
    (ho : Odd p) (hpv : WithZero.log (w (p : K)) ≠ 0)
    (F : CuspRootFamily w p a false z d) (l : RootLabel (p^a/2)) :
    F.roots l ≠ 2 ∧ w (F.roots l-2) = 1 := by
  let c := blockCentre (endpoint K false) (fun i : Fin (p^a/2) => centre false z i.val) (rootBlock l)
  have hc : w (c-2) = 1 := by
    cases l with
    | none =>
      change w ((-2 : K)-2) = 1
      rw [show (-2 : K)-2 = -(2^2) by ring, w.map_neg,map_pow,Module27.two_value_one w p ho hpv,one_pow]
    | some l =>
      rcases l with ⟨i,b⟩
      obtain ⟨hi,hh⟩ := Module28.half_index (ho.pow : Odd (p^a)) (Finset.mem_range.mpr i.isLt)
      exact Module27.opposite_minus_value w p a ho hz hi hh hpv
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hpos : 0 < v (F.roots l-c) := (bound_positive (p := p)).trans (F.deep l)
  have hunit : v (1 : K) = 0 := Module24.normalized_unit w p (map_one w)
  have hlt : w (F.roots l-c) < 1 := by
    have h := (Module30.normalized_lt_iff w p hp0 hpv one_ne_zero (sub_ne_zero.mpr (F.displacement_ne l))).1
      (show v (1 : K) < v (F.roots l-c) by rw [hunit]; exact hpos)
    simpa only [map_one] using h
  have hlt' : w (F.roots l-c) < w (c-2) := by rw [hc]; exact hlt
  have he := Module30.strict_distance w (F.roots l) c 2 hlt'
  rw [hc] at he
  refine ⟨?_,he⟩
  intro hn
  rw [hn,sub_self,map_zero] at he
  exact zero_ne_one he

/-- At cusp one the fixed point 2 forms a twin with the exceptional root;
its distance to every other twin is the corresponding centre offset. -/
theorem fixed_root_positive [Fact (Nat.Prime p)] [CharZero K] (a : ℕ) {z d : K} (hz : IsPrimitiveRoot z (p^a))
    (ho : Odd p) (hpv : WithZero.log (w (p : K)) ≠ 0)
    (F : CuspRootFamily w p a true z d) :
    F.roots none ≠ 2 ∧ v (F.roots none-2) = v d-2*(a : ℚ) ∧
      ∀ i : Fin (p^a/2), ∀ b : Bool, F.roots (some (i,b)) ≠ 2 ∧
        v (F.roots (some (i,b))-2) = centreDepth w p z i.val := by
  refine ⟨F.displacement_ne none,F.simple_depth,?_⟩
  intro i b
  have hi := Finset.mem_range.mpr i.isLt
  have hn : Odd (p^a) := ho.pow
  have he := offset_data w p a hz hn hi hpv true
  have hc : centre true z i.val ≠ (2 : K) := centre_ne_endpoint hz hn hi true
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hnear : v (centre true z i.val-2) < v (F.roots (some (i,b))-centre true z i.val) := by
    change v (centre true z i.val-endpoint K true) < _
    rw [he.1]
    exact he.2.2.trans_lt (F.deep (some (i,b)))
  have hlt := (Module30.normalized_lt_iff w p hp0 hpv (sub_ne_zero.mpr hc)
    (sub_ne_zero.mpr (F.displacement_ne (some (i,b))))).1 hnear
  have h := Module30.strict_distance w (F.roots (some (i,b))) (centre true z i.val) 2 hlt
  refine ⟨?_,(norm_eq_of_value w p h).trans he.1⟩
  intro heq
  rw [heq,sub_self,map_zero] at h
  exact (w.ne_zero_iff.mpr (sub_ne_zero.mpr hc)) h.symm

/-- Signed perturbations 4xi and -4(1-xi) have the required normalized order. -/
theorem signed_perturbation_order [CharZero K] (s : Bool) (x : K) (hx : x ≠ 0) (ho : Odd p)
    (hpv : WithZero.log (w (p : K)) ≠ 0) :
    v (if s then -(4*x) else 4*x) = v x := by
  cases s
  · exact Module30.four_perturbation_order w p ho hpv hx
  · change v (-(4*x)) = v x
    rw [show v (-(4*x)) = v (4*x) from Module24.normalized_neg w p _]
    exact Module30.four_perturbation_order w p ho hpv hx

/-- Manuscript p>=5 specialization, once the finite complete valued-field
realization of the simultaneous square scales is supplied. -/
theorem twin_splitting_zero [Fact (Nat.Prime p)] [CharZero K] [IsAdicComplete M ↥O] (a : ℕ)
    {z : K} (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hp : 5 ≤ p) (xi : K) (hxi : xi ≠ 0)
    (hpv : WithZero.log (w (p : K)) ≠ 0) (hk : 2*(a : ℚ)+1 ≤ v xi)
    (b : Fin (p^a/2) → K)
    (hscale : ∀ i, (b i)^2*(complementary (p^a) false z i.val).eval (centre false z i.val) = 4*xi) :
    Nonempty (CuspRootFamily w p a false z (4*xi)) := by
  apply cusp_root_family w p a hz ho false (4*xi) (mul_ne_zero (by norm_num) hxi) hpv _ b hscale
  rw [Module30.four_perturbation_order w p ho hpv hxi]
  exact deep_general (p := p) a (v xi) hp hk

end CompleteFamily

section Ternary
variable {K : Type*} [Field K] [CharZero K]
variable (w : Valuation K ℤᵐ⁰)
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "v" => Module25.vnorm w 3
local notation "O" => w.valuationSubring
local notation "M" => IsLocalRing.maximalIdeal ↥O

/-- Both ternary cusp branches, with the fixed point accounted for.
At cusp one x is 1-xi, not xi. -/
theorem ternary_twins [IsAdicComplete M ↥O] (a : ℕ)
    {z : K} (hz : IsPrimitiveRoot z (3^a)) (s : Bool) (x : K) (hx : x ≠ 0)
    (hpv : WithZero.log (w (3 : K)) ≠ 0) (hk : 2*(a : ℚ)+2 ≤ v x)
    (b : Fin (3^a/2) → K)
    (hscale : ∀ i, (b i)^2*(complementary (3^a) s z i.val).eval (centre s z i.val) =
      (if s then -(4*x) else 4*x)) :
    ∃ F : CuspRootFamily w 3 a s z (if s then -(4*x) else 4*x),
      (∀ l, F.roots l ≠ 2) ∧
      (s = false → ∀ l, w (F.roots l-2) = 1) ∧
      (s = true → v (F.roots none-2) = v x-2*(a : ℚ) ∧
        ∀ i : Fin (3^a/2), ∀ b' : Bool, v (F.roots (some (i,b'))-2) = centreDepth w 3 z i.val) := by
  have ho : Odd (3 : ℕ) := by decide
  have hpv' : WithZero.log (w ((3 : ℕ) : K)) ≠ 0 := by
    rw [show ((3 : ℕ) : K) = (3 : K) by norm_num]
    exact hpv
  let d := if s then -(4*x) else 4*x
  have hd : d ≠ 0 := by
    cases s
    · exact mul_ne_zero (by norm_num) hx
    · exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hx)
  have hdv : v d = v x := signed_perturbation_order w 3 s x hx ho hpv'
  have hdeep : 2*(2/((3 : ℚ)-1)) ≤ v d-2*(a : ℚ) := by
    rw [hdv]
    exact deep_ternary a (v x) hk
  obtain ⟨F⟩ := cusp_root_family w 3 a hz ho s d hd hpv' hdeep b hscale
  cases s
  · exact ⟨F,fun l => (fixed_root_negative w 3 a hz ho hpv' F l).1,
      fun _ l => (fixed_root_negative w 3 a hz ho hpv' F l).2,fun h => (by cases h)⟩
  · obtain ⟨h0,hdepth,ht⟩ := fixed_root_positive w 3 a hz ho hpv' F
    refine ⟨F,?_,fun h => (by cases h),fun _ => ⟨hdepth.trans (by rw [hdv]),fun i b' => (ht i b').2⟩⟩
    intro l
    cases l with
    | none => exact h0
    | some l => exact (ht l.1 l.2).1
end Ternary

end
end PaperIIClean.Module31

#print axioms PaperIIClean.Module31.scalePolynomial
#print axioms PaperIIClean.Module31.scaleQuadratic_monic
#print axioms PaperIIClean.Module31.scalePolynomial_monic
#print axioms PaperIIClean.Module31.scaleExtension_finite
#print axioms PaperIIClean.Module31.scaleExtension_roots
#print axioms PaperIIClean.Module31.endpoint
#print axioms PaperIIClean.Module31.centre
#print axioms PaperIIClean.Module31.cuspBase
#print axioms PaperIIClean.Module31.cuspPolynomial
#print axioms PaperIIClean.Module31.complementary
#print axioms PaperIIClean.Module31.cusp_factor
#print axioms PaperIIClean.Module31.cusp_simple_factor
#print axioms PaperIIClean.Module31.cusp_simple_coefficient
#print axioms PaperIIClean.Module31.cusp_degree
#print axioms PaperIIClean.Module31.centre_ne_endpoint
#print axioms PaperIIClean.Module31.centres_ne
#print axioms PaperIIClean.Module31.complementary_ne_zero
#print axioms PaperIIClean.Module31.endpoint_map
#print axioms PaperIIClean.Module31.centre_map
#print axioms PaperIIClean.Module31.complementary_map
#print axioms PaperIIClean.Module31.complementary_eval_map
#print axioms PaperIIClean.Module31.cuspScalePolynomial
#print axioms PaperIIClean.Module31.cuspScaleExtension_finite
#print axioms PaperIIClean.Module31.cuspScaleExtension_equations
#print axioms PaperIIClean.Module31.cuspScaleExtension_actual
#print axioms PaperIIClean.Module31.centreDepth
#print axioms PaperIIClean.Module31.norm_sub_swap
#print axioms PaperIIClean.Module31.offset_data
#print axioms PaperIIClean.Module31.centre_distance_bound
#print axioms PaperIIClean.Module31.complementary_order
#print axioms PaperIIClean.Module31.bound_positive
#print axioms PaperIIClean.Module31.deep_general
#print axioms PaperIIClean.Module31.deep_ternary
#print axioms PaperIIClean.Module31.norm_eq_of_value
#print axioms PaperIIClean.Module31.centre_bounds_manuscript
#print axioms PaperIIClean.Module31.quadratic_coeff_manuscript
#print axioms PaperIIClean.Module31.twin_scale_data
#print axioms PaperIIClean.Module31.signed_twin
#print axioms PaperIIClean.Module31.signed_simple
#print axioms PaperIIClean.Module31.RootLabel
#print axioms PaperIIClean.Module31.rootBlock
#print axioms PaperIIClean.Module31.blockCentre
#print axioms PaperIIClean.Module31.rootAt
#print axioms PaperIIClean.Module31.label_injective
#print axioms PaperIIClean.Module31.labelled_exhaustion
#print axioms PaperIIClean.Module31.blocks_injective
#print axioms PaperIIClean.Module31.block_distance_bound
#print axioms PaperIIClean.Module31.normalized_cross
#print axioms PaperIIClean.Module31.CuspRootFamily
#print axioms PaperIIClean.Module31.cusp_root_family
#print axioms PaperIIClean.Module31.fixed_root_negative
#print axioms PaperIIClean.Module31.fixed_root_positive
#print axioms PaperIIClean.Module31.signed_perturbation_order
#print axioms PaperIIClean.Module31.twin_splitting_zero
#print axioms PaperIIClean.Module31.ternary_twins


/-! The double-centre set is independent of the chosen primitive root.
Use the actual Dickson factorization, then construct a bijection of
the finite centre indices. No assertion about the root permutation
is assumed. -/
namespace PaperIIClean.Module31
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem centre_exists_other_generator {N : ℕ} {z z' : K}
    (hz : IsPrimitiveRoot z N) (hz' : IsPrimitiveRoot z' N)
    (ho : Odd N) (s : Bool) (i : Fin (N/2)) :
    ∃ j : Fin (N/2), centre s z i.val = centre s z' j.val := by
  classical
  let c := centre s z i.val
  have hroot : (cuspBase K N s).eval c = 0 := by
    rw [cusp_factor hz ho (Finset.mem_range.mpr i.isLt) s]
    simp [c]
  rw [cusp_simple_factor hz' ho s, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hroot
  have hne : c - endpoint K s ≠ 0 :=
    sub_ne_zero.mpr (centre_ne_endpoint hz ho (Finset.mem_range.mpr i.isLt) s)
  have hG : (Module28.G (Finset.range (N/2)) (centre s z')).eval c = 0 := by
    have hs := (mul_eq_zero.mp hroot).resolve_left hne
    rw [pow_two] at hs
    rcases mul_eq_zero.mp hs with h | h <;> exact h
  unfold Module28.G at hG
  rw [Polynomial.eval_prod] at hG
  obtain ⟨j,hj,he⟩ := Finset.prod_eq_zero_iff.mp hG
  refine ⟨⟨j,Finset.mem_range.mp hj⟩,?_⟩
  simpa only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero] using he

theorem centres_reindex {N : ℕ} {z z' : K}
    (hz : IsPrimitiveRoot z N) (hz' : IsPrimitiveRoot z' N)
    (ho : Odd N) (s : Bool) :
    ∃ e : Fin (N/2) ≃ Fin (N/2),
      ∀ i, centre s z i.val = centre s z' (e i).val := by
  classical
  let h := centre_exists_other_generator hz hz' ho s
  let e : Fin (N/2) → Fin (N/2) := fun i => Classical.choose (h i)
  have he : ∀ i, centre s z i.val = centre s z' (e i).val :=
    fun i => Classical.choose_spec (h i)
  have hi : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    by_contra hne
    apply centres_ne hz ho (Finset.mem_range.mpr i.isLt)
      (Finset.mem_range.mpr j.isLt) hne s
    rw [he i,he j,hij]
  exact ⟨Equiv.ofBijective e ⟨hi,Finite.surjective_of_injective hi⟩,he⟩

end
end PaperIIClean.Module31
#print axioms PaperIIClean.Module31.centres_reindex
