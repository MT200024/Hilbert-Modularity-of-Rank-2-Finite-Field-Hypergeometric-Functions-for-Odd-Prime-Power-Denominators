import PaperIIClean.IntegralCuspRescaling
import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

/-! Paper II, prop:twin-splitting-zero, prop:ternary-twins.
Hensel lifting of the actual integral rescalings. The reciprocal trick
is necessary because the integral rescaled polynomials need not be monic.
The local valuation ring is assumed adically complete; the construction
of a common finite complete extension containing all scales is separate. -/
namespace PaperIIClean.Module30
open Polynomial WithZero
noncomputable section

section Hensel
variable {R : Type*} [CommRing R] [IsLocalRing R]
local notation "M" => IsLocalRing.maximalIdeal R
local notation "k" => R ⧸ M
local notation "red" => Ideal.Quotient.mk M
local instance : Field k := Ideal.Quotient.field _

/-- Evaluation commutes with a coefficient ring homomorphism. -/
theorem eval_reduce (f : R[X]) (a : R) :
    (f.map red).eval (red a) = red (f.eval a) := by
  rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_at_apply]

/-- A simple reduced root gives a unit derivative at any lift. -/
theorem derivative_unit (f : R[X]) (a : R)
    (h : (derivative (f.map red)).eval (red a) ≠ 0) :
    IsUnit ((derivative f).eval a) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
  change red ((derivative f).eval a) ≠ 0
  rw [← eval_reduce, ← Polynomial.derivative_map]
  exact h

/-- Uniqueness in one residue class, without a monicity assumption. -/
theorem lift_unique (f : R[X]) (a b : R)
    (ha : f.eval a = 0) (hb : f.eval b = 0) (hab : red a = red b)
    (hd : (derivative (f.map red)).eval (red a) ≠ 0) : a = b := by
  apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub ha hb _ (derivative_unit f a hd)
  intro hu
  have hnon := (hu.map red).ne_zero
  apply hnon
  rw [map_sub, hab, sub_self]

/-- The reciprocal of a polynomial with constant coefficient -1 becomes monic after negation. -/
theorem reciprocal_monic (f : R[X]) (h : f.coeff 0 = -1) : (-f.reverse).Monic := by
  have ht : f.natTrailingDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Polynomial.natTrailingDegree_le_of_ne_zero
    rw [h]
    exact neg_ne_zero.mpr one_ne_zero
  have hc : f.trailingCoeff = -1 := by
    change f.coeff f.natTrailingDegree = -1
    rw [ht, h]
  change (-f.reverse).leadingCoeff = 1
  rw [leadingCoeff_neg, reverse_leadingCoeff, hc, neg_neg]

/-- Fixed-degree reflection commutes with reduction even when degree drops. -/
theorem reciprocal_reduction (f : R[X]) (r : ℕ) (hn : r ≤ f.natDegree)
    (hf : f.map red = X^r-1) :
    (-f.reverse).map red = X^(f.natDegree-r)*(X^r-1) := by
  rw [Polynomial.map_neg, Polynomial.reverse, ← Polynomial.reflect_map, hf,
    Polynomial.reflect_sub, Polynomial.reflect_monomial, Polynomial.reflect_one,
    Polynomial.revAt_le hn, neg_sub]
  rw [mul_sub, ← pow_add, Nat.sub_add_cancel hn, mul_one]

/-- Multiplying by a power of X preserves simplicity at a nonzero root. -/
theorem power_times_simple {F : Type*} [Field F] (g : F[X]) (n : ℕ) (a : F)
    (ha : a ≠ 0) (hr : g.eval a = 0) (hd : (derivative g).eval a ≠ 0) :
    ((X^n)*g).eval a = 0 ∧ (derivative ((X^n)*g)).eval a ≠ 0 := by
  constructor
  · simp [eval_mul, hr]
  · rw [derivative_mul, eval_add, eval_mul, eval_mul, hr, mul_zero, zero_add, eval_pow, eval_X]
    exact mul_ne_zero (pow_ne_zero _ ha) hd

omit [IsLocalRing R] in
/-- A unit root of the reciprocal yields a root of the original polynomial. -/
theorem reciprocal_root (f : R[X]) (u : Rˣ)
    (h : (-f.reverse).eval (u : R) = 0) : f.eval (↑u⁻¹ : R) = 0 := by
  have hh : f.reverse.eval (u : R) = 0 := by simpa only [eval_neg, neg_eq_zero] using h
  let : Invertible (u : R) := u.invertible
  -- Instead use the fixed degree reflection identity directly on the reflected polynomial.
  have hd : (f.reverse).natDegree ≤ f.natDegree := f.reverse_natDegree_le
  have he := Polynomial.eval₂_reflect_mul_pow (RingHom.id R) (u : R) f.natDegree f.reverse hd
  have href : reflect f.natDegree f.reverse = f := by
    rw [Polynomial.reverse, Polynomial.reflect_reflect]
  rw [href] at he
  have hh' : f.eval (↑u⁻¹ : R) * (u : R)^f.natDegree = 0 := by
    simpa only [eval₂_id, invOf_units, hh] using he
  -- Cancel the unit power without requiring an integral-domain hypothesis.
  have hm := congrArg (fun x : R => x*(↑u⁻¹ : R)^f.natDegree) hh'
  rw [mul_assoc, ← mul_pow] at hm
  simpa using hm

/-- Actual Hensel existence for the nonmonic rescalings, via a monic reciprocal.
The residue class a is self-inverse (in our applications ±1). -/
theorem hensel_unit_constant [IsAdicComplete M R]
    (f : R[X]) (r : ℕ) (hn : r ≤ f.natDegree) (hc : f.coeff 0 = -1)
    (hf : f.map red = X^r-1) (a : R)
    (ha : (red a)^2 = 1) (hr : (X^r-1 : k[X]).eval (red a) = 0)
    (hd : (derivative (X^r-1 : k[X])).eval (red a) ≠ 0) :
    ∃! x : R, f.eval x = 0 ∧ red x = red a := by
  have ha0 : red a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  let g := -f.reverse
  have hg : g.Monic := reciprocal_monic f hc
  have hgr : g.map red = X^(f.natDegree-r)*(X^r-1) := reciprocal_reduction f r hn hf
  obtain ⟨hroot, hder⟩ := power_times_simple (X^r-1 : k[X]) (f.natDegree-r) (red a) ha0 hr hd
  rw [← hgr] at hroot hder
  have hm : g.eval a ∈ M := Ideal.Quotient.eq_zero_iff_mem.mp ((eval_reduce g a).symm.trans hroot)
  have hunit : IsUnit (red ((derivative g).eval a)) := by
    apply isUnit_iff_ne_zero.mpr
    rw [← eval_reduce, ← Polynomial.derivative_map]
    exact hder
  obtain ⟨y, hy, hyM⟩ := HenselianRing.is_henselian (R := R) (I := M) g hg a hm hunit
  have hyred : red y = red a := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hyM
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hyunit : IsUnit y := (IsLocalRing.residue_ne_zero_iff_isUnit y).1 (hyred.symm ▸ ha0)
  obtain ⟨u, hu⟩ := hyunit
  have hur : red (u : R) = red a := by rw [hu, hyred]
  let x : R := ↑u⁻¹
  have hx : f.eval x = 0 := by
    apply reciprocal_root f u
    rw [hu]
    exact hy
  have hxred : red x = red a := by
    have hprod : red (u : R)*red x = 1 := by rw [← map_mul]; simp [x]
    rw [hur] at hprod
    have he : red a * (red x - red a) = 0 := by
      rw [mul_sub, hprod, ← pow_two, ha, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha0)
  refine ⟨x, ⟨hx,hxred⟩, ?_⟩
  intro b hb
  apply lift_unique f b x hb.1 hx (hb.2.trans hxred.symm)
  rw [hf, hb.2]
  exact hd

/-- Degree cannot drop below r when the reduced polynomial is X^r-1. -/
theorem rescale_degree (f : R[X]) (r : ℕ) (hr : 0 < r) (hf : f.map red = X^r-1) : r ≤ f.natDegree := by
  apply le_natDegree_of_ne_zero
  intro h
  have he := congrArg (fun P : k[X] => P.coeff r) hf
  simp [Polynomial.coeff_map, h, coeff_sub, coeff_X_pow, coeff_one, hr.ne'] at he

/-- The two simple residue classes of a quadratic rescaling lift uniquely. -/
theorem hensel_twin [IsAdicComplete M R] (f : R[X])
    (hc : f.coeff 0 = -1) (hf : f.map red = X^2-1) (h2 : (2 : k) ≠ 0) :
    (∃! x : R, f.eval x = 0 ∧ red x = 1) ∧
    (∃! x : R, f.eval x = 0 ∧ red x = -1) := by
  obtain ⟨_h1, _hm1, hd1, hdm1⟩ := Module29.reduced_twin_simple h2
  have hn := rescale_degree f 2 (by decide) hf
  constructor
  · simpa only [map_one] using hensel_unit_constant f 2 hn hc hf 1 (by simp) (by simp) (by simpa using hd1)
  · simpa only [map_neg, map_one] using hensel_unit_constant f 2 hn hc hf (-1) (by simp) (by simp) (by simpa using hdm1)

/-- The simple residue class of a linear rescaling lifts uniquely. -/
theorem hensel_simple [IsAdicComplete M R] (f : R[X])
    (hc : f.coeff 0 = -1) (hf : f.map red = X-1) :
    ∃! x : R, f.eval x = 0 ∧ red x = 1 := by
  have hf' : f.map red = X^1-1 := by simpa using hf
  have hn := rescale_degree f 1 (by decide) hf'
  simpa only [map_one] using hensel_unit_constant f 1 hn hc hf' 1 (by simp) (by simp) (by simp)
end Hensel

section Valuations
variable {K : Type*} [Field K]
variable (w : Valuation K ℤᵐ⁰)
local notation "O" => w.valuationSubring
local notation "M" => IsLocalRing.maximalIdeal ↥O
local notation "red" => Ideal.Quotient.mk M
local notation "inc" => w.valuationSubring.subtype
local instance : Field (↥O ⧸ M) := Ideal.Quotient.field _

/-- Nonzero reduction means that the multiplicative valuation equals one. -/
theorem residue_unit_value (x : ↥O) (hx : red x ≠ 0) : w (inc x) = 1 := by
  have hle : w (inc x) ≤ 1 := (w.mem_valuationSubring_iff _).1 x.property
  apply le_antisymm hle
  by_contra! hlt
  apply hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Valuation.mem_maximalIdeal_iff K w).2 hlt)

/-- The two lifts and their difference are units. -/
theorem twin_unit_values (x y : ↥O) (hx : red x = 1) (hy : red y = -1)
    (h2 : (2 : ↥O ⧸ M) ≠ 0) :
    w (inc x) = 1 ∧ w (inc y) = 1 ∧ w (inc x-inc y) = 1 := by
  refine ⟨residue_unit_value w x (hx.symm ▸ one_ne_zero),
    residue_unit_value w y (hy.symm ▸ neg_ne_zero.mpr one_ne_zero), ?_⟩
  have h : red (x-y) ≠ 0 := by
    rw [map_sub, hx, hy, show (1 : ↥O ⧸ M)-(-1) = 2 by ring]
    exact h2
  simpa only [map_sub] using residue_unit_value w (x-y) h

/-- An integral polynomial root transports through the exact affine rescaling. -/
theorem affine_root (P : K[X]) (F : Polynomial ↥O) (c b d : K) (x : ↥O)
    (hP : P.comp (C c+C b*X) = C d*(F.map inc)) (hx : F.eval x = 0) :
    P.eval (c+b*inc x) = 0 := by
  have h := congrArg (fun Q : K[X] => Q.eval (inc x)) hP
  have hmap : (F.map inc).eval (inc x) = inc (F.eval x) := by
    rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_at_apply]
  simpa only [eval_comp, eval_add, eval_mul, eval_C, eval_X, hmap, hx, map_zero, mul_zero] using h

/-- Conversely, every root in the affine disc gives an integral rescaled root. -/
theorem affine_root_back (P : K[X]) (F : Polynomial ↥O) (c b d : K) (x : ↥O)
    (hd : d ≠ 0) (hP : P.comp (C c+C b*X) = C d*(F.map inc))
    (hx : P.eval (c+b*inc x) = 0) : F.eval x = 0 := by
  have h := congrArg (fun Q : K[X] => Q.eval (inc x)) hP
  have hmap : (F.map inc).eval (inc x) = inc (F.eval x) := by
    rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_at_apply]
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, hmap, hx] at h
  have hz : inc (F.eval x) = 0 := (mul_eq_zero.mp h.symm).resolve_left hd
  exact Subtype.val_injective (by simpa using hz)

/-- The exact displacement and pair distance, from the actual unit lifts. -/
theorem twin_displacements (c b : K) (x y : ↥O) (hx : red x = 1) (hy : red y = -1)
    (h2 : (2 : ↥O ⧸ M) ≠ 0) :
    w (c+b*inc x-c) = w b ∧ w (c+b*inc y-c) = w b ∧
    w ((c+b*inc x)-(c+b*inc y)) = w b := by
  obtain ⟨h1,h2',h3⟩ := twin_unit_values w x y hx hy h2
  constructor
  · rw [show c+b*inc x-c = b*inc x by ring, map_mul, h1, mul_one]
  constructor
  · rw [show c+b*inc y-c = b*inc y by ring, map_mul, h2', mul_one]
  · rw [show c+b*inc x-(c+b*inc y) = b*(inc x-inc y) by ring, map_mul, h3, mul_one]

/-- A point of the closed affine disc has an integral coordinate. -/
theorem disc_coordinate (c b t : K) (hb : b ≠ 0) (ht : w (t-c) ≤ w b) :
    ∃ x : ↥O, t = c+b*inc x := by
  have hv : w ((t-c)/b) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_iff₀ (lt_of_le_of_ne zero_le (Ne.symm (w.ne_zero_iff.mpr hb)))).2 (by simpa only [one_mul] using ht)
  refine ⟨⟨(t-c)/b, (w.mem_valuationSubring_iff _).2 hv⟩, ?_⟩
  change t = c+b*((t-c)/b)
  field_simp [hb]; ring

/-- The rescaled polynomial has exactly two roots in the given closed disc.
This proves existence as well as uniqueness and exact multiplicative distances. -/
theorem lift_twin_disc [IsAdicComplete M ↥O] (P : K[X]) (F : Polynomial ↥O)
    (c b d : K) (hb : b ≠ 0) (hd : d ≠ 0)
    (hP : P.comp (C c+C b*X) = C d*(F.map inc))
    (hc : F.coeff 0 = -1) (hf : F.map red = X^2-1) (h2 : (2 : ↥O ⧸ M) ≠ 0) :
    ∃ u v : K, u ≠ v ∧ P.eval u = 0 ∧ P.eval v = 0 ∧
      w (u-c) = w b ∧ w (v-c) = w b ∧ w (u-v) = w b ∧
      ∀ t : K, P.eval t = 0 → w (t-c) ≤ w b → t = u ∨ t = v := by
  obtain ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyu⟩⟩ := hensel_twin F hc hf h2
  obtain ⟨h1,h2',h3⟩ := twin_displacements w c b x y hx.2 hy.2 h2
  refine ⟨c+b*inc x,c+b*inc y, ?_, affine_root w P F c b d x hP hx.1,
    affine_root w P F c b d y hP hy.1,h1,h2',h3,?_⟩
  · intro h
    rw [h, sub_self, map_zero] at h3
    exact (w.ne_zero_iff.mpr hb) h3.symm
  · intro t ht htval
    obtain ⟨z,hz⟩ := disc_coordinate w c b t hb htval
    rw [hz] at ht
    have hzroot := affine_root_back w P F c b d z hd hP ht
    have hzr := eval_reduce F z
    rw [hf, hzroot, map_zero, eval_sub, eval_pow, eval_X, eval_one] at hzr
    have hprod : (red z-1)*(red z+1) = 0 := by linear_combination hzr
    rcases mul_eq_zero.mp hprod with hp | hm
    · left
      have he := hxu z ⟨hzroot, sub_eq_zero.mp hp⟩
      rw [hz, he]
    · right
      have hm' : red z = -1 := by
        calc
          red z = (red z+1)-1 := by ring
          _ = -1 := by rw [hm]; ring
      have he := hyu z ⟨hzroot, hm'⟩
      rw [hz, he]

/-- The simple root is unique in the rescaled disc and has the exact displacement. -/
theorem lift_simple_disc [IsAdicComplete M ↥O] (P : K[X]) (F : Polynomial ↥O)
    (c b d : K) (hb : b ≠ 0) (hd : d ≠ 0)
    (hP : P.comp (C c+C b*X) = C d*(F.map inc))
    (hc : F.coeff 0 = -1) (hf : F.map red = X-1) :
    ∃ u : K, P.eval u = 0 ∧ w (u-c) = w b ∧
      ∀ t : K, P.eval t = 0 → w (t-c) ≤ w b → t = u := by
  obtain ⟨x,hx,hxu⟩ := hensel_simple F hc hf
  have hv := residue_unit_value w x (hx.2.symm ▸ one_ne_zero)
  refine ⟨c+b*inc x,affine_root w P F c b d x hP hx.1,?_,?_⟩
  · rw [show c+b*inc x-c = b*inc x by ring,map_mul,hv,mul_one]
  · intro t ht htval
    obtain ⟨z,hz⟩ := disc_coordinate w c b t hb htval
    rw [hz] at ht
    have hzroot := affine_root_back w P F c b d z hd hP ht
    have hzr := eval_reduce F z
    rw [hf,hzroot,map_zero,eval_sub,eval_X,eval_one] at hzr
    rw [hz,hxu z ⟨hzroot,sub_eq_zero.mp hzr⟩]

/-- The actual twin rescaling has constant coefficient -1. -/
theorem twin_constant (s : Finset ℕ) (f : ℕ → K) (e c b : K) :
    (Module29.twinPoly w s f e c b).coeff 0 = -1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [Module29.twinPoly]

/-- The actual simple rescaling has constant coefficient -1. -/
theorem simple_constant (s : Finset ℕ) (f : ℕ → K) (e b : K) :
    (Module29.simplePoly w s f e b).coeff 0 = -1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [Module29.simplePoly]

/-- A complete local twin construction for the actual complementary factor. -/
theorem actual_twin_disc [IsAdicComplete M ↥O] (s : Finset ℕ) (f : ℕ → K) (e c b d : K)
    (hb : b ≠ 0) (hd : d ≠ 0) (he : w b < w (c-e)) (hs : ∀ i ∈ s, w b < w (c-f i))
    (P : K[X]) (hP : P = (X-C c)^2*((X-C e)*(Module28.G s f)^2))
    (hscale : b^2*((X-C e)*(Module28.G s f)^2).eval c = d) (h2 : (2 : ↥O ⧸ M) ≠ 0) :
    ∃ u v : K, u ≠ v ∧ (P-C d).eval u = 0 ∧ (P-C d).eval v = 0 ∧
      w (u-c) = w b ∧ w (v-c) = w b ∧ w (u-v) = w b ∧
      ∀ t : K, (P-C d).eval t = 0 → w (t-c) ≤ w b → t = u ∨ t = v := by
  exact lift_twin_disc w (P-C d) (Module29.twinPoly w s f e c b) c b d hb hd
    (Module29.twinPoly_identity w s f e c b d he hs P hP hscale)
    (twin_constant w s f e c b) (Module29.twinPoly_reduction w s f e c b) h2

/-- A complete local simple-root construction for the actual centre product. -/
theorem actual_simple_disc [IsAdicComplete M ↥O] (s : Finset ℕ) (f : ℕ → K) (e b d : K)
    (hb : b ≠ 0) (hd : d ≠ 0) (hs : ∀ i ∈ s, w b < w (e-f i))
    (P : K[X]) (hP : P = (X-C e)*(Module28.G s f)^2)
    (hscale : b*((Module28.G s f).eval e)^2 = d) :
    ∃ u : K, (P-C d).eval u = 0 ∧ w (u-e) = w b ∧
      ∀ t : K, (P-C d).eval t = 0 → w (t-e) ≤ w b → t = u := by
  exact lift_simple_disc w (P-C d) (Module29.simplePoly w s f e b) e b d hb hd
    (Module29.simplePoly_identity w s f e b d hs P hP hscale)
    (simple_constant w s f e b) (Module29.simplePoly_reduction w s f e b)

/-- Exact valuation of a nonzero quadratic scale, using the verified coefficient order. -/
theorem quadratic_scale_order (p : ℕ) (b h d : K) (hb : b ≠ 0) (hh : h ≠ 0)
    (hscale : b^2*h = d)
    : Module25.vnorm w p d = 2*Module25.vnorm w p b + Module25.vnorm w p h := by
  rw [← hscale]
  unfold Module25.vnorm
  rw [Module24.normalized_mul w p _ _ (pow_ne_zero _ hb) hh, pow_two,
    Module24.normalized_mul w p _ _ hb hb]
  ring

/-- Strict order on the normalized valuation reverses multiplicative order. -/
theorem normalized_lt_iff (p : ℕ) (hp0 : (p : K) ≠ 0)
    (hpval : WithZero.log (w (p : K)) ≠ 0) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    Module25.vnorm w p x < Module25.vnorm w p y ↔ w y < w x := by
  have hneg : WithZero.log (w (p : K)) < 0 := by
    have h := (WithZero.log_lt_log (w.ne_zero_iff.mpr hp0) (one_ne_zero : (1 : ℤᵐ⁰) ≠ 0)).2
      (Module27.prime_value_lt_one w p hpval)
    simpa only [WithZero.log_one] using h
  have hnegq : ((WithZero.log (w (p : K)) : ℤ) : ℚ) < 0 := by exact_mod_cast hneg
  unfold Module25.vnorm Module23.normalizedOrder
  rw [div_lt_div_right_of_neg hnegq]
  constructor
  · intro h
    apply (WithZero.log_lt_log (w.ne_zero_iff.mpr hy) (w.ne_zero_iff.mpr hx)).1
    exact_mod_cast h
  · intro h
    have hh := (WithZero.log_lt_log (w.ne_zero_iff.mpr hy) (w.ne_zero_iff.mpr hx)).2 h
    exact_mod_cast hh

/-- Multiplication by four does not change the normalized order of a nonzero perturbation. -/
theorem four_perturbation_order [CharZero K] (p : ℕ) (hodd : Odd p)
    (hpval : WithZero.log (w (p : K)) ≠ 0) {x : K} (hx : x ≠ 0) :
    Module25.vnorm w p (4*x) = Module25.vnorm w p x := by
  have h4 : w (4 : K) = 1 := by
    rw [show (4 : K) = (2 : K)^2 by norm_num, map_pow, Module27.two_value_one w p hodd hpval, one_pow]
  unfold Module25.vnorm
  rw [Module24.normalized_mul w p _ _ (by norm_num : (4 : K) ≠ 0) hx,
    Module24.normalized_unit w p h4, zero_add]

/-- The precise quadratic scale order follows from the already proved coefficient order. -/
theorem twin_scale_depth (p a : ℕ) (b h d : K) (hd : d ≠ 0)
    (hscale : b^2*h = d) (e : ℚ)
    (hc : Module25.vnorm w p h = 2*(a : ℚ)-e) :
    Module25.vnorm w p b = (Module25.vnorm w p d-2*(a : ℚ)+e)/2 := by
  have hb : b ≠ 0 := by intro he; apply hd; rw [← hscale, he]; simp
  have hh : h ≠ 0 := by intro he; apply hd; rw [← hscale, he, mul_zero]
  have hq := quadratic_scale_order w p b h d hb hh hscale
  rw [hc] at hq
  linarith

/-- The exceptional scale is explicitly constructed, not assumed to exist. -/
theorem simple_scale_depth [CharZero K] (p a : ℕ) [Fact (Nat.Prime p)]
    (hpval : WithZero.log (w (p : K)) ≠ 0) (d : K) (hd : d ≠ 0) :
    ∃ g : K, g ≠ 0 ∧ g*((p : K)^a)^2 = d ∧
      Module25.vnorm w p g = Module25.vnorm w p d-2*(a : ℚ) := by
  have hp : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hN : ((p : K)^a)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp)
  let g := d/((p : K)^a)^2
  have hg : g ≠ 0 := div_ne_zero hd hN
  have hscale : g*((p : K)^a)^2 = d := by
    dsimp [g]
    field_simp [hN]
  refine ⟨g,hg,hscale,?_⟩
  have h := quadratic_scale_order w p ((p : K)^a) g d (pow_ne_zero _ hp) hg (by rw [mul_comm]; exact hscale)
  rw [Module27.prime_power_order w p a hpval] at h
  linarith

/-- Specialization to the actual negative centre at cusp zero. -/
theorem negative_Dickson_twin [CharZero K] [IsAdicComplete M ↥O] {z : K} {N i : ℕ}
    (hz : IsPrimitiveRoot z N) (hodd : Odd N) (hi : i ∈ Finset.range (N/2))
    (b d : K) (hb : b ≠ 0) (hd : d ≠ 0) (h2 : (2 : ↥O ⧸ M) ≠ 0)
    (he : w b < w (Module25.centreMinus z (i+1)-(-2)))
    (hs : ∀ j ∈ (Finset.range (N/2)).erase i, w b < w (Module25.centreMinus z (i+1)-Module25.centreMinus z (j+1)))
    (hscale : b^2*((X-C (-2))*(Module28.G ((Finset.range (N/2)).erase i)
      (fun j => Module25.centreMinus z (j+1)))^2).eval (Module25.centreMinus z (i+1)) = d) :
    let c := Module25.centreMinus z (i+1)
    let Q := Module26.D K N+C 2-C d
    ∃ u v : K, u ≠ v ∧ Q.eval u = 0 ∧ Q.eval v = 0 ∧
      w (u-c) = w b ∧ w (v-c) = w b ∧ w (u-v) = w b ∧
      ∀ t : K, Q.eval t = 0 → w (t-c) ≤ w b → t = u ∨ t = v := by
  dsimp only
  exact actual_twin_disc w _ _ _ _ b d hb hd he hs _ (Module29.negative_twin_factor hz hodd hi) hscale h2

/-- Specialization to the actual positive centre at cusp one. -/
theorem positive_Dickson_twin [CharZero K] [IsAdicComplete M ↥O] {z : K} {N i : ℕ}
    (hz : IsPrimitiveRoot z N) (hodd : Odd N) (hi : i ∈ Finset.range (N/2))
    (b d : K) (hb : b ≠ 0) (hd : d ≠ 0) (h2 : (2 : ↥O ⧸ M) ≠ 0)
    (he : w b < w (Module25.centrePlus z (i+1)-2))
    (hs : ∀ j ∈ (Finset.range (N/2)).erase i, w b < w (Module25.centrePlus z (i+1)-Module25.centrePlus z (j+1)))
    (hscale : b^2*((X-C 2)*(Module28.G ((Finset.range (N/2)).erase i)
      (fun j => Module25.centrePlus z (j+1)))^2).eval (Module25.centrePlus z (i+1)) = d) :
    let c := Module25.centrePlus z (i+1)
    let Q := Module26.D K N-C 2-C d
    ∃ u v : K, u ≠ v ∧ Q.eval u = 0 ∧ Q.eval v = 0 ∧
      w (u-c) = w b ∧ w (v-c) = w b ∧ w (u-v) = w b ∧
      ∀ t : K, Q.eval t = 0 → w (t-c) ≤ w b → t = u ∨ t = v := by
  dsimp only
  exact actual_twin_disc w _ _ _ _ b d hb hd he hs _ (Module29.positive_twin_factor hz hodd hi) hscale h2

/-- Cusp-zero simple root of the actual Dickson perturbation. -/
theorem negative_Dickson_simple [CharZero K] [IsAdicComplete M ↥O] {z : K} {N : ℕ}
    (hz : IsPrimitiveRoot z N) (hodd : Odd N) (g d : K) (hg : g ≠ 0) (hd : d ≠ 0)
    (hs : ∀ j ∈ Finset.range (N/2), w g < w ((-2 : K)-Module25.centreMinus z (j+1)))
    (hscale : g*(N : K)^2 = d) :
    let Q := Module26.D K N+C 2-C d
    ∃ u : K, Q.eval u = 0 ∧ w (u-(-2)) = w g ∧
      ∀ t : K, Q.eval t = 0 → w (t-(-2)) ≤ w g → t = u := by
  dsimp only
  exact lift_simple_disc w _ _ _ g d hg hd (Module29.negative_simple_rescale w hz hodd g d hs hscale)
    (simple_constant w _ _ _ _) (Module29.simplePoly_reduction w _ _ _ _)

/-- Cusp-one simple root of the actual Dickson perturbation. -/
theorem positive_Dickson_simple [CharZero K] [IsAdicComplete M ↥O] {z : K} {N : ℕ}
    (hz : IsPrimitiveRoot z N) (hodd : Odd N) (g d : K) (hg : g ≠ 0) (hd : d ≠ 0)
    (hs : ∀ j ∈ Finset.range (N/2), w g < w ((2 : K)-Module25.centrePlus z (j+1)))
    (hscale : g*(N : K)^2 = d) :
    let Q := Module26.D K N-C 2-C d
    ∃ u : K, Q.eval u = 0 ∧ w (u-2) = w g ∧
      ∀ t : K, Q.eval t = 0 → w (t-2) ≤ w g → t = u := by
  dsimp only
  exact lift_simple_disc w _ _ _ g d hg hd (Module29.positive_simple_rescale w hz hodd g d hs hscale)
    (simple_constant w _ _ _ _) (Module29.simplePoly_reduction w _ _ _ _)

/-- An actual valuation satisfies the strong triangle inequality on differences. -/
theorem difference_triangle (a b c : K) : w (a-c) ≤ max (w (a-b)) (w (b-c)) := by
  rw [show a-c = (a-b)+(b-c) by ring]
  exact w.map_add_le (le_max_left _ _) (le_max_right _ _)

/-- Exact preservation of distance under a deeper perturbation. -/
theorem strict_distance (a b c : K) (h : w (a-b) < w (b-c)) : w (a-c) = w (b-c) := by
  have hle := difference_triangle w a b c
  rw [max_eq_right h.le] at hle
  apply le_antisymm hle
  by_contra! hn
  have htri := difference_triangle w b a c
  have hsym : w (b-a) = w (a-b) := by rw [show b-a = -(a-b) by ring,w.map_neg]
  rw [hsym] at htri
  exact (not_lt_of_ge htri) (max_lt_iff.mpr ⟨h,hn⟩)

/-- Exact cross-disc separation on the actual valued field. -/
theorem cross_distance (c c' u v : K) (hu : w (u-c) < w (c-c'))
    (hv : w (v-c') < w (c-c')) : w (u-v) = w (c-c') := by
  have h := strict_distance w u c c' hu
  have hs : w (c'-u) = w (u-c') := by rw [show c'-u = -(u-c') by ring,w.map_neg]
  have h' : w (v-c') < w (c'-u) := by rw [hs,h]; exact hv
  have hh := strict_distance w v c' u h'
  rw [hs,h] at hh
  rw [show u-v = -(v-u) by ring,w.map_neg,hh]

/-- Centres with strictly smaller closed-disc radii give disjoint discs. -/
theorem actual_discs_disjoint (c c' b b' t : K)
    (hb : w b < w (c-c')) (hb' : w b' < w (c-c')) :
    ¬ (w (t-c) ≤ w b ∧ w (t-c') ≤ w b') := by
  intro h
  have hh := cross_distance w c c' t t (h.1.trans_lt hb) (h.2.trans_lt hb')
  rw [sub_self,map_zero] at hh
  rw [← hh] at hb
  exact (not_lt_of_ge zero_le) hb

end Valuations

section Enumeration
variable {K : Type*} [Field K]

/-- A finite set of distinct roots of size equal to the degree exhausts every root. -/
theorem root_exhaustion (P : K[X]) (hP : P ≠ 0) (S : Finset K)
    (hS : ∀ x ∈ S, P.eval x = 0) (hcard : S.card = P.natDegree) :
    ∀ x : K, P.eval x = 0 → x ∈ S := by
  classical
  intro x hx
  by_contra hn
  apply hP
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (insert x S)
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact hS y hy
  · rw [Finset.card_insert_of_notMem hn,hcard]
    omega

end Enumeration
end
end PaperIIClean.Module30

#print axioms PaperIIClean.Module30.eval_reduce
#print axioms PaperIIClean.Module30.derivative_unit
#print axioms PaperIIClean.Module30.lift_unique
#print axioms PaperIIClean.Module30.reciprocal_monic
#print axioms PaperIIClean.Module30.reciprocal_reduction
#print axioms PaperIIClean.Module30.power_times_simple
#print axioms PaperIIClean.Module30.reciprocal_root
#print axioms PaperIIClean.Module30.hensel_unit_constant
#print axioms PaperIIClean.Module30.rescale_degree
#print axioms PaperIIClean.Module30.hensel_twin
#print axioms PaperIIClean.Module30.hensel_simple
#print axioms PaperIIClean.Module30.residue_unit_value
#print axioms PaperIIClean.Module30.twin_unit_values
#print axioms PaperIIClean.Module30.affine_root
#print axioms PaperIIClean.Module30.affine_root_back
#print axioms PaperIIClean.Module30.twin_displacements
#print axioms PaperIIClean.Module30.disc_coordinate
#print axioms PaperIIClean.Module30.lift_twin_disc
#print axioms PaperIIClean.Module30.lift_simple_disc
#print axioms PaperIIClean.Module30.twin_constant
#print axioms PaperIIClean.Module30.simple_constant
#print axioms PaperIIClean.Module30.actual_twin_disc
#print axioms PaperIIClean.Module30.actual_simple_disc
#print axioms PaperIIClean.Module30.quadratic_scale_order
#print axioms PaperIIClean.Module30.normalized_lt_iff
#print axioms PaperIIClean.Module30.four_perturbation_order
#print axioms PaperIIClean.Module30.twin_scale_depth
#print axioms PaperIIClean.Module30.simple_scale_depth
#print axioms PaperIIClean.Module30.negative_Dickson_twin
#print axioms PaperIIClean.Module30.positive_Dickson_twin
#print axioms PaperIIClean.Module30.negative_Dickson_simple
#print axioms PaperIIClean.Module30.positive_Dickson_simple
#print axioms PaperIIClean.Module30.difference_triangle
#print axioms PaperIIClean.Module30.strict_distance
#print axioms PaperIIClean.Module30.cross_distance
#print axioms PaperIIClean.Module30.actual_discs_disjoint
#print axioms PaperIIClean.Module30.root_exhaustion
