import NormalizedEulerKummerField
import DicksonQuotientFixedField
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Away.Basic

/-! Construct the manuscript involution on the concrete Kummer quotient.
All homomorphisms below act on the actual field defined in the verified
NormalizedEulerKummerField module. The field-to-smooth-curve comparison
remains a separate obligation. -/
namespace PaperIIExternal.NormalizedEuler
open Polynomial
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K)

theorem radicand_ne_zero : radicand K xi ≠ 0 := by
  intro h
  have hv := PaperIIClean.Step9.euler_value K xi
  change RatFunc.polynomialValuationX K (radicand K xi) = WithZero.exp (-1 : ℤ) at hv
  rw [h, map_zero] at hv
  have hlog := congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) hv
  rw [WithZero.log_exp] at hlog
  have hz : WithZero.log (0 : WithZero (Multiplicative ℤ)) = 0 := rfl
  rw [hz] at hlog
  omega

theorem base_denominator_ne_zero : (1 : RatFunc K) - RatFunc.X ≠ 0 := by
  intro h
  apply radicand_ne_zero K (0 : K)
  simp [radicand, h]

theorem base_numerator_factor_ne_zero : (1 : RatFunc K) - RatFunc.C xi * RatFunc.X ≠ 0 := by
  intro h
  apply radicand_ne_zero K xi
  simp [radicand, h]

theorem reciprocalX_transcendental (hxi : xi ≠ 0) :
    Transcendental K ((RatFunc.C xi * RatFunc.X)⁻¹ : RatFunc K) := by
  intro h
  apply RatFunc.transcendental_X (K := K)
  have hc : (RatFunc.C xi : RatFunc K) ≠ 0 := by
    intro h0
    apply hxi
    apply RatFunc.C_injective
    simpa using h0
  have ha : IsAlgebraic K (RatFunc.C xi : RatFunc K) := by
    change IsAlgebraic K (algebraMap K (RatFunc K) xi)
    exact isAlgebraic_algebraMap xi
  have hprod := ha.inv.mul h.inv
  rw [inv_inv] at hprod
  have heq : (RatFunc.C xi : RatFunc K)⁻¹ * (RatFunc.C xi * RatFunc.X) = RatFunc.X := by
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rwa [heq] at hprod

def reciprocalBase (hxi : xi ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  (IntermediateField.adjoin K
    ({(RatFunc.C xi * RatFunc.X)⁻¹} : Set (RatFunc K))).val.comp
    (RatFunc.algEquivOfTranscendental _
      (reciprocalX_transcendental K xi hxi)).toAlgHom

theorem reciprocalBase_X (hxi : xi ≠ 0) :
    reciprocalBase K xi hxi RatFunc.X = (RatFunc.C xi * RatFunc.X)⁻¹ := by
  exact RatFunc.algEquivOfTranscendental_X _
    (reciprocalX_transcendental K xi hxi)

theorem reciprocalBase_radicand (hxi : xi ≠ 0) :
    reciprocalBase K xi hxi (radicand K xi) = (radicand K xi)⁻¹ := by
  have hc : (RatFunc.C xi : RatFunc K) ≠ 0 := by
    intro hz
    apply hxi
    apply RatFunc.C_injective
    simpa using hz
  have hx : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h1 := base_denominator_ne_zero K
  have h2 := base_numerator_factor_ne_zero K xi
  have h3 : (1 : RatFunc K) - (RatFunc.C xi * RatFunc.X)⁻¹ ≠ 0 := by
    intro hz
    have h := (sub_eq_zero.mp hz).symm
    have h' : RatFunc.C xi * RatFunc.X = (1 : RatFunc K) := by
      simpa only [inv_inv, inv_one] using congrArg (fun t : RatFunc K => t⁻¹) h
    exact h2 (sub_eq_zero.mpr h'.symm)
  have hconst : reciprocalBase K xi hxi (RatFunc.C xi) = RatFunc.C xi :=
    (reciprocalBase K xi hxi).commutes xi
  unfold radicand
  simp only [map_div₀, map_mul, map_sub, map_one, reciprocalBase_X, hconst]
  have hd : (-1 : RatFunc K) + RatFunc.X * RatFunc.C xi ≠ 0 := by
    intro hz
    apply h2
    linear_combination -hz
  field_simp [hc, hx, h1, h2, h3, hd] <;> ring
  all_goals
    calc
      _ = (1 - RatFunc.X) *
          ((-1 : RatFunc K) + RatFunc.X * RatFunc.C xi) *
          ((-1 : RatFunc K) + RatFunc.X * RatFunc.C xi)⁻¹ := by ring
      _ = 1 - RatFunc.X := by rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]

/-- Algebra maps out of the rational function field agree once they
agree on the genuine transcendental generator. -/
theorem ratFunc_algHom_ext {F : Type u} [Field F] [Algebra K F]
    (f g : RatFunc K →ₐ[K] F) (h : f RatFunc.X = g RatFunc.X) : f = g := by
  have hp (p : K[X]) :
      f (algebraMap K[X] (RatFunc K) p) =
      g (algebraMap K[X] (RatFunc K) p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add,hp,hq]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        map_mul, map_pow, map_mul, map_pow, h]
      have hc : f (RatFunc.C c) = g (RatFunc.C c) :=
        (f.commutes c).trans (g.commutes c).symm
      rw [hc]
  apply AlgHom.ext
  intro b
  rw [← RatFunc.num_div_denom b, map_div₀, map_div₀, hp, hp]

section Actual
variable (N : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi N))]
local notation "E" => EulerField K xi N
local notation "P" => kummerPolynomial K xi N
local notation "x" => xCoordinate K xi N
local notation "U" => uCoordinate K xi N

def reciprocalCoefficientMap (hxi : xi ≠ 0) : RatFunc K →ₐ[K] E :=
  (AdjoinRoot.ofAlgHom K P).comp (reciprocalBase K xi hxi)

theorem reciprocal_root_relation (hxi : xi ≠ 0) :
    Polynomial.eval₂ (reciprocalCoefficientMap K xi N hxi).toRingHom U⁻¹
      (kummerPolynomial K xi N) = 0 := by
  change ((X : Polynomial (RatFunc K))^N - C (radicand K xi)).eval₂
    (reciprocalCoefficientMap K xi N hxi).toRingHom U⁻¹ = 0
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, inv_pow, uCoordinate_pow]
  change (algebraMap (RatFunc K) E (radicand K xi))⁻¹ -
    algebraMap (RatFunc K) E (reciprocalBase K xi hxi (radicand K xi)) = 0
  rw [reciprocalBase_radicand, map_inv₀, sub_self]

def inversionHom (hxi : xi ≠ 0) : E →ₐ[K] E :=
  AdjoinRoot.liftAlgHom P (reciprocalCoefficientMap K xi N hxi) U⁻¹
    (reciprocal_root_relation K xi N hxi)

theorem inversionHom_x (hxi : xi ≠ 0) :
    inversionHom K xi N hxi x = (algebraMap K E xi * x)⁻¹ := by
  change (AdjoinRoot.liftAlgHom P (reciprocalCoefficientMap K xi N hxi) U⁻¹
    (reciprocal_root_relation K xi N hxi)) (AdjoinRoot.of P RatFunc.X) = _
  set_option backward.isDefEq.respectTransparency false in
    rw [AdjoinRoot.liftAlgHom_of]
  change algebraMap (RatFunc K) E (reciprocalBase K xi hxi RatFunc.X) = _
  rw [reciprocalBase_X, map_inv₀, map_mul]
  rfl

theorem inversionHom_u (hxi : xi ≠ 0) :
    inversionHom K xi N hxi U = U⁻¹ :=
  AdjoinRoot.liftAlgHom_root P _ _ _

theorem inversionHom_square (hxi : xi ≠ 0) :
    (inversionHom K xi N hxi).comp (inversionHom K xi N hxi) = AlgHom.id K E := by
  apply AdjoinRoot.algHom_ext'
  · apply ratFunc_algHom_ext K
    change inversionHom K xi N hxi (inversionHom K xi N hxi x) = x
    rw [inversionHom_x, map_inv₀, map_mul, AlgHom.commutes, inversionHom_x]
    have hxiE : algebraMap K E xi ≠ 0 := by
      intro hz
      exact hxi ((algebraMap K E).injective (hz.trans (map_zero _).symm))
    field_simp [hxiE,xCoordinate_ne_zero K xi N] <;> ring
  · change inversionHom K xi N hxi (inversionHom K xi N hxi U) = U
    rw [inversionHom_u, map_inv₀, inversionHom_u, inv_inv]

def eulerInvolution (hxi : xi ≠ 0) : E ≃ₐ[K] E :=
  AlgEquiv.ofAlgHom (inversionHom K xi N hxi) (inversionHom K xi N hxi)
    (inversionHom_square K xi N hxi) (inversionHom_square K xi N hxi)

theorem eulerInvolution_x (hxi : xi ≠ 0) :
    eulerInvolution K xi N hxi x = (algebraMap K E xi * x)⁻¹ :=
  inversionHom_x K xi N hxi

theorem eulerInvolution_u (hxi : xi ≠ 0) :
    eulerInvolution K xi N hxi U = U⁻¹ :=
  inversionHom_u K xi N hxi

theorem uCoordinate_inv_ne_self (hN : N ≠ 0) : U⁻¹ ≠ U := by
  intro hm
  have hu := uCoordinate_ne_zero K xi N hN
  have h2 : U^2 = 1 := by
    rw [pow_two]
    calc
      U * U = U⁻¹ * U := congrArg (fun t : E => t * U) hm.symm
      _ = 1 := inv_mul_cancel₀ hu
  have hp : (U^N)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm N 2, pow_mul, h2, one_pow]
  rw [uCoordinate_pow, ← map_pow] at hp
  have hr : (radicand K xi)^2 = 1 :=
    (algebraMap (RatFunc K) E).injective (hp.trans (map_one _).symm)
  have hv := congrArg (fun t : RatFunc K => RatFunc.polynomialValuationX K t) hr
  have hv0 := PaperIIClean.Step9.euler_value K xi
  change RatFunc.polynomialValuationX K (radicand K xi) = WithZero.exp (-1 : ℤ) at hv0
  rw [map_pow, map_one, hv0] at hv
  have hlog := congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) hv
  rw [WithZero.log_pow, WithZero.log_exp] at hlog
  norm_num at hlog

theorem actual_euler_quadratic :
    algebraMap K E xi*x^2-(1+U^N)*x+U^N=0 := by
  have hx1 : 1 - x ≠ 0 := by
    intro hz
    apply base_denominator_ne_zero K
    apply (algebraMap (RatFunc K) E).injective
    simpa only [map_sub, map_one, xCoordinate, map_zero] using hz
  have h := uCoordinate_pow K xi N
  change U^N = algebraMap (RatFunc K) E
    (RatFunc.X*(1-RatFunc.C xi*RatFunc.X)/(1-RatFunc.X)) at h
  rw [map_div₀,map_mul,map_sub,map_one,map_mul,map_sub,map_one] at h
  change U^N = x*(1-algebraMap K E xi*x)/(1-x) at h
  have h' := (eq_div_iff hx1).mp h
  linear_combination h'

end Actual


/- The actual deck action on the normalized Kummer function field.
This is the field-level prerequisite for cyclic quotient transfer, not
an assumed Jacobian action or a certificate of Proposition 15. -/
section Deck
variable (N : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi N))]
local notation "E" => EulerField K xi N
local notation "P" => kummerPolynomial K xi N
local notation "x" => xCoordinate K xi N
local notation "U" => uCoordinate K xi N

theorem deck_root_relation (z : K) (hz : z ^ N = 1) :
    Polynomial.eval₂ (AdjoinRoot.ofAlgHom K P).toRingHom
      (algebraMap K E z * U) P = 0 := by
  change ((X : Polynomial (RatFunc K))^N - C (radicand K xi)).eval₂
    (AdjoinRoot.ofAlgHom K P).toRingHom (algebraMap K E z * U) = 0
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  change (algebraMap K E z * U)^N -
    algebraMap (RatFunc K) E (radicand K xi) = 0
  rw [mul_pow, ← map_pow, hz, map_one, one_mul, uCoordinate_pow, sub_self]

def deckHom (z : K) (hz : z ^ N = 1) : E →ₐ[K] E :=
  AdjoinRoot.liftAlgHom P (AdjoinRoot.ofAlgHom K P)
    (algebraMap K E z * U) (deck_root_relation K xi N z hz)

theorem deckHom_x (z : K) (hz : z ^ N = 1) :
    deckHom K xi N z hz x = x := by
  change (AdjoinRoot.liftAlgHom P (AdjoinRoot.ofAlgHom K P)
    (algebraMap K E z * U) (deck_root_relation K xi N z hz))
      (AdjoinRoot.of P RatFunc.X) = _
  set_option backward.isDefEq.respectTransparency false in
    rw [AdjoinRoot.liftAlgHom_of]
  rfl

theorem deckHom_u (z : K) (hz : z ^ N = 1) :
    deckHom K xi N z hz U = algebraMap K E z * U :=
  AdjoinRoot.liftAlgHom_root P _ _ _

theorem deckRoot_inv (z : K) (hz : z ^ N = 1) :
    z⁻¹ ^ N = 1 := by
  rw [inv_pow, hz, inv_one]

theorem deckHom_inverse_comp (z w : K) (hz : z ^ N = 1)
    (hw : w ^ N = 1) (h : w*z = 1) :
    (deckHom K xi N z hz).comp (deckHom K xi N w hw) =
      AlgHom.id K E := by
  apply AdjoinRoot.algHom_ext'
  · apply ratFunc_algHom_ext K
    change deckHom K xi N z hz (deckHom K xi N w hw x) = x
    simp only [deckHom_x]
  · change deckHom K xi N z hz (deckHom K xi N w hw U) = U
    simp only [deckHom_u, map_mul, AlgHom.commutes]
    rw [← mul_assoc, ← map_mul, h, map_one, one_mul]

def eulerDeck (z : K) (hz : z ^ N = 1) (hz0 : z ≠ 0) : E ≃ₐ[K] E :=
  AlgEquiv.ofAlgHom (deckHom K xi N z hz)
    (deckHom K xi N z⁻¹ (deckRoot_inv K N z hz))
    (deckHom_inverse_comp K xi N z z⁻¹ hz
      (deckRoot_inv K N z hz) (inv_mul_cancel₀ hz0))
    (deckHom_inverse_comp K xi N z⁻¹ z (deckRoot_inv K N z hz)
      hz (mul_inv_cancel₀ hz0))

/-- The actual involution intertwines the deck maps with inversion of
the root of unity. This is equality of K-algebra maps, not merely of
coordinate expressions in an unrelated field. -/
theorem deckHom_involution_intertwines (z : K) (hz : z ^ N = 1)
    (hz0 : z ≠ 0) (hN : N ≠ 0) (hxi : xi ≠ 0) :
    (inversionHom K xi N hxi).comp (deckHom K xi N z hz) =
      (deckHom K xi N z⁻¹ (deckRoot_inv K N z hz)).comp
        (inversionHom K xi N hxi) := by
  apply AdjoinRoot.algHom_ext'
  · apply ratFunc_algHom_ext K
    change inversionHom K xi N hxi (deckHom K xi N z hz x) =
      deckHom K xi N z⁻¹ (deckRoot_inv K N z hz)
        (inversionHom K xi N hxi x)
    simp only [deckHom_x, inversionHom_x, map_inv₀, map_mul, AlgHom.commutes]
  · change inversionHom K xi N hxi (deckHom K xi N z hz U) =
      deckHom K xi N z⁻¹ (deckRoot_inv K N z hz)
        (inversionHom K xi N hxi U)
    simp only [deckHom_u, inversionHom_u, map_mul, AlgHom.commutes, map_inv₀]
    have hzE : algebraMap K E z ≠ 0 := by
      intro he
      exact hz0 ((algebraMap K E).injective (he.trans (map_zero _).symm))
    have hu := uCoordinate_ne_zero K xi N hN
    field_simp [hzE, hu] <;> ring

/-! Actual affine and infinity coordinate subalgebras inside the
normalized Euler field. The deck maps restrict to these subalgebras;
identification of their spectra with the smooth proper model and
gluing on the localized overlap remain explicit next obligations. -/
def eulerHyperellipticV : E :=
  2 * algebraMap K E xi * x - (1 + U^N)

theorem eulerHyperellipticV_sq :
    (eulerHyperellipticV K xi N)^2 =
      (U^N)^2 + 2*(1-2*algebraMap K E xi)*U^N+1 := by
  unfold eulerHyperellipticV
  linear_combination 4 * algebraMap K E xi * actual_euler_quadratic K xi N

theorem deckHom_u_pow (z : K) (hz : z^N = 1) :
    deckHom K xi N z hz (U^N) = U^N := by
  rw [map_pow, deckHom_u, mul_pow, ← map_pow, hz, map_one, one_mul]

theorem deckHom_hyperellipticV (z : K) (hz : z^N = 1) :
    deckHom K xi N z hz (eulerHyperellipticV K xi N) =
      eulerHyperellipticV K xi N := by
  unfold eulerHyperellipticV
  simp only [map_sub, map_mul, map_add, map_one, map_ofNat,
    AlgHom.commutes, deckHom_x, deckHom_u_pow]

def eulerChartU (infinity : Bool) : E :=
  if infinity then U⁻¹ else U

def eulerChartV (infinity : Bool) : E :=
  if infinity then eulerHyperellipticV K xi N / U^N
  else eulerHyperellipticV K xi N

def eulerChart (infinity : Bool) : Subalgebra K E :=
  Algebra.adjoin K ({eulerChartU K xi N infinity,
    eulerChartV K xi N infinity} : Set E)

theorem deckHom_chartU (z : K) (hz : z^N = 1) (hz0 : z ≠ 0)
    (hN : N ≠ 0) (infinity : Bool) :
    deckHom K xi N z hz (eulerChartU K xi N infinity) =
      algebraMap K E (if infinity then z⁻¹ else z) *
        eulerChartU K xi N infinity := by
  cases infinity
  · simpa only [eulerChartU, Bool.false_eq_true, if_false] using
      deckHom_u K xi N z hz
  · simp only [eulerChartU, if_true, map_inv₀, deckHom_u]
    have hzE : algebraMap K E z ≠ 0 := by
      intro he
      exact hz0 ((algebraMap K E).injective (he.trans (map_zero _).symm))
    have hu := uCoordinate_ne_zero K xi N hN
    field_simp [hzE, hu] <;> ring

theorem deckHom_chartV (z : K) (hz : z^N = 1) (infinity : Bool) :
    deckHom K xi N z hz (eulerChartV K xi N infinity) =
      eulerChartV K xi N infinity := by
  cases infinity <;>
    simp only [eulerChartV, Bool.false_eq_true, if_false, if_true,
      map_div₀, deckHom_hyperellipticV, deckHom_u_pow]

theorem deckHom_chart_mem (z : K) (hz : z^N = 1) (hz0 : z ≠ 0)
    (hN : N ≠ 0) (infinity : Bool) (y : E)
    (hy : y ∈ eulerChart K xi N infinity) :
    deckHom K xi N z hz y ∈ eulerChart K xi N infinity := by
  let A := eulerChart K xi N infinity
  have hu : eulerChartU K xi N infinity ∈ A :=
    Algebra.subset_adjoin (by simp)
  have hv : eulerChartV K xi N infinity ∈ A :=
    Algebra.subset_adjoin (by simp)
  have hle : A ≤ A.comap (deckHom K xi N z hz) := by
    change Algebra.adjoin K _ ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change t ∈ ({eulerChartU K xi N infinity,
      eulerChartV K xi N infinity} : Set E) at ht
    change deckHom K xi N z hz t ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rw [deckHom_chartU K xi N z hz hz0 hN]
      exact A.mul_mem (A.algebraMap_mem _) hu
    · rw [deckHom_chartV K xi N z hz]
      exact hv
  exact hle hy

/-- Restrict the actual field map to each affine coordinate ring. -/
def eulerChartDeckHom (z : K) (hz : z^N = 1) (hz0 : z ≠ 0)
    (hN : N ≠ 0) (infinity : Bool) :
    eulerChart K xi N infinity →ₐ[K] eulerChart K xi N infinity where
  toFun y := ⟨deckHom K xi N z hz y,
    deckHom_chart_mem K xi N z hz hz0 hN infinity y y.property⟩
  map_one' := Subtype.ext (map_one (deckHom K xi N z hz))
  map_mul' a b := Subtype.ext (map_mul (deckHom K xi N z hz) (a : E) (b : E))
  map_zero' := Subtype.ext (map_zero (deckHom K xi N z hz))
  map_add' a b := Subtype.ext (map_add (deckHom K xi N z hz) (a : E) (b : E))
  commutes' c := Subtype.ext ((deckHom K xi N z hz).commutes c)

theorem eulerChartDeckHom_inverse_comp (z w : K) (hz : z^N = 1)
    (hw : w^N = 1) (hz0 : z ≠ 0) (hw0 : w ≠ 0) (hN : N ≠ 0)
    (h : w*z = 1) (infinity : Bool) :
    (eulerChartDeckHom K xi N z hz hz0 hN infinity).comp
      (eulerChartDeckHom K xi N w hw hw0 hN infinity) =
        AlgHom.id K (eulerChart K xi N infinity) := by
  apply AlgHom.ext
  intro a
  apply Subtype.ext
  change deckHom K xi N z hz (deckHom K xi N w hw (a : E)) = (a : E)
  have hh := deckHom_inverse_comp K xi N z w hz hw h
  exact DFunLike.congr_fun hh (a : E)

/-- Actual algebra equivalence on each chart subalgebra. -/
def eulerChartDeck (z : K) (hz : z^N = 1) (hz0 : z ≠ 0)
    (hN : N ≠ 0) (infinity : Bool) :
    eulerChart K xi N infinity ≃ₐ[K] eulerChart K xi N infinity :=
  AlgEquiv.ofAlgHom
    (eulerChartDeckHom K xi N z hz hz0 hN infinity)
    (eulerChartDeckHom K xi N z⁻¹ (deckRoot_inv K N z hz)
      (inv_ne_zero hz0) hN infinity)
    (eulerChartDeckHom_inverse_comp K xi N z z⁻¹ hz
      (deckRoot_inv K N z hz) hz0 (inv_ne_zero hz0) hN
      (inv_mul_cancel₀ hz0) infinity)
    (eulerChartDeckHom_inverse_comp K xi N z⁻¹ z
      (deckRoot_inv K N z hz) hz (inv_ne_zero hz0) hz0 hN
      (mul_inv_cancel₀ hz0) infinity)


/-- Actual subring obtained by adjoining the inverse chart coordinate.
The localization universal property and gluing remain to be proved. -/
def eulerChartOverlap (infinity : Bool) : Subalgebra K E :=
  Algebra.adjoin K (insert (eulerChartU K xi N infinity)
    (insert (eulerChartU K xi N infinity)⁻¹
      ({eulerChartV K xi N infinity} : Set E)))

theorem eulerChart_le_overlap (infinity : Bool) :
    eulerChart K xi N infinity ≤ eulerChartOverlap K xi N infinity := by
  unfold eulerChart eulerChartOverlap
  apply Algebra.adjoin_le_iff.mpr
  intro a ha
  apply Algebra.subset_adjoin
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
  rcases ha with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- Both inverse-coordinate subrings are equal inside the concrete field. -/
theorem eulerChartOverlap_eq (hN : N ≠ 0) :
    eulerChartOverlap K xi N false = eulerChartOverlap K xi N true := by
  let V := eulerHyperellipticV K xi N
  let A := Algebra.adjoin K (insert U (insert U⁻¹ ({V} : Set E)))
  let B := Algebra.adjoin K (insert U⁻¹ (insert U ({V / U^N} : Set E)))
  have haU : U ∈ A := Algebra.subset_adjoin (by simp)
  have haI : U⁻¹ ∈ A := Algebra.subset_adjoin (by simp)
  have haV : V ∈ A := Algebra.subset_adjoin (by simp)
  have hbU : U ∈ B := Algebra.subset_adjoin (by simp)
  have hbI : U⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have hbV : V / U^N ∈ B := Algebra.subset_adjoin (by simp)
  have hu : U ≠ 0 := uCoordinate_ne_zero K xi N hN
  have hab : A ≤ B := by
    change Algebra.adjoin K (insert U (insert U⁻¹ ({V} : Set E))) ≤ B
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact hbU
    · exact hbI
    · have hh := B.mul_mem hbV (B.pow_mem hbU N)
      rwa [div_mul_cancel₀ _ (pow_ne_zero N hu)] at hh
  have hba : B ≤ A := by
    change Algebra.adjoin K (insert U⁻¹ (insert U ({V / U^N} : Set E))) ≤ A
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact haI
    · exact haU
    · change V / U^N ∈ A
      rw [div_eq_mul_inv, ← inv_pow]
      exact A.mul_mem haV (A.pow_mem haI N)
  have heq : A = B := le_antisymm hab hba
  simpa only [A, B, V, eulerChartOverlap, eulerChartU, eulerChartV,
    Bool.false_eq_true, if_false, if_true, inv_inv] using heq

/-- The field deck action preserves the concrete common-open candidate. -/
theorem deckHom_overlap_mem (z : K) (hz : z^N = 1) (hz0 : z ≠ 0)
    (hN : N ≠ 0) (y : E)
    (hy : y ∈ eulerChartOverlap K xi N false) :
    deckHom K xi N z hz y ∈ eulerChartOverlap K xi N false := by
  let V := eulerHyperellipticV K xi N
  let A := Algebra.adjoin K (insert U (insert U⁻¹ ({V} : Set E)))
  have hu : U ∈ A := Algebra.subset_adjoin (by simp)
  have hi : U⁻¹ ∈ A := Algebra.subset_adjoin (by simp)
  have hv : V ∈ A := Algebra.subset_adjoin (by simp)
  have hle : A ≤ A.comap (deckHom K xi N z hz) := by
    change Algebra.adjoin K (insert U (insert U⁻¹ ({V} : Set E))) ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change deckHom K xi N z hz t ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · rw [deckHom_u]
      exact A.mul_mem (A.algebraMap_mem _) hu
    · have he : deckHom K xi N z hz U⁻¹ = algebraMap K E z⁻¹ * U⁻¹ := by
        simpa only [eulerChartU, if_true] using
          deckHom_chartU K xi N z hz hz0 hN true
      rw [he]
      exact A.mul_mem (A.algebraMap_mem _) hi
    · change deckHom K xi N z hz (eulerHyperellipticV K xi N) ∈ A
      rw [deckHom_hyperellipticV]
      exact hv
  have hy' : y ∈ A := by
    simpa only [A, V, eulerChartOverlap, eulerChartU, eulerChartV,
      Bool.false_eq_true, if_false] using hy
  have hout : deckHom K xi N z hz y ∈ A := hle hy'
  simpa only [A, V, eulerChartOverlap, eulerChartU, eulerChartV,
    Bool.false_eq_true, if_false] using hout


/-- The actual first coordinate as an element of its chart ring. -/
def eulerChartCoordinate (infinity : Bool) : eulerChart K xi N infinity :=
  ⟨eulerChartU K xi N infinity, Algebra.subset_adjoin (by simp)⟩

/-- The actual overlap is a localization of each chart, with the inclusion
as its structure map. -/
theorem eulerChartOverlap_isLocalization (hN : N ≠ 0) (infinity : Bool) :
    letI : Algebra (eulerChart K xi N infinity) (eulerChartOverlap K xi N infinity) :=
      (Subalgebra.inclusion (eulerChart_le_overlap K xi N infinity)).toRingHom.toAlgebra
    IsLocalization.Away (eulerChartCoordinate K xi N infinity)
      (eulerChartOverlap K xi N infinity) := by
  let A := eulerChart K xi N infinity
  let L := eulerChartOverlap K xi N infinity
  let u := eulerChartU K xi N infinity
  let a : A := eulerChartCoordinate K xi N infinity
  letI : Algebra A L :=
    (Subalgebra.inclusion (eulerChart_le_overlap K xi N infinity)).toRingHom.toAlgebra
  change IsLocalization (Submonoid.powers a) L
  have hu : u ∈ A := a.property
  have hv : eulerChartV K xi N infinity ∈ A := Algebra.subset_adjoin (by simp)
  have hu0 : u ≠ 0 := by
    cases infinity <;> simp [u, eulerChartU, uCoordinate_ne_zero K xi N hN]
  have hi : u⁻¹ ∈ L := Algebra.subset_adjoin (by simp [u])
  have hunit : IsUnit (algebraMap A L a) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨u⁻¹, hi⟩, ?_⟩
    apply Subtype.ext
    change u * u⁻¹ = 1
    exact mul_inv_cancel₀ hu0
  let D : Subalgebra K E :=
    { carrier := {y | ∃ r : ℕ, y * u^r ∈ A}
      algebraMap_mem' := by
        intro c
        exact ⟨0, by simpa using A.algebraMap_mem c⟩
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨0, by simp⟩
      add_mem' := by
        intro lhsElem y hx hy
        obtain ⟨r, hr⟩ := hx
        obtain ⟨s, hs⟩ := hy
        refine ⟨r+s, ?_⟩
        change (lhsElem+y)*u^(r+s) ∈ A
        rw [show (lhsElem+y)*u^(r+s) = (lhsElem*u^r)*u^s + (y*u^s)*u^r by
          rw [pow_add]; ring]
        exact A.add_mem (A.mul_mem hr (A.pow_mem hu s))
          (A.mul_mem hs (A.pow_mem hu r))
      mul_mem' := by
        intro lhsElem y hx hy
        obtain ⟨r, hr⟩ := hx
        obtain ⟨s, hs⟩ := hy
        refine ⟨r+s, ?_⟩
        change (lhsElem*y)*u^(r+s) ∈ A
        rw [show (lhsElem*y)*u^(r+s) = (lhsElem*u^r)*(y*u^s) by rw [pow_add]; ring]
        exact A.mul_mem hr hs }
  have hle : L ≤ D := by
    change Algebra.adjoin K (insert u (insert u⁻¹
      ({eulerChartV K xi N infinity} : Set E))) ≤ D
    apply Algebra.adjoin_le_iff.mpr
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    change ∃ r : ℕ, y * u^r ∈ A
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, by simpa using hu⟩
    · exact ⟨1, by simpa [inv_mul_cancel₀ hu0] using A.one_mem⟩
    · exact ⟨0, by simpa using hv⟩
  apply (isLocalization_iff (Submonoid.powers a) L).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨r, hr⟩ := y.property
    change IsUnit (algebraMap A L (y : A))
    rw [← hr, map_pow]
    exact hunit.pow r
  · intro z
    have hz : (z : E) ∈ D := hle z.property
    change ∃ r : ℕ, (z : E) * u^r ∈ A at hz
    obtain ⟨r, hr⟩ := hz
    refine ⟨(⟨(z : E)*u^r, hr⟩, ⟨a^r, ⟨r, rfl⟩⟩), ?_⟩
    apply Subtype.ext
    change (z : E) * ((a^r : A) : E) = (z : E)*u^r
    rw [show ((a^r : A) : E) = u^r from map_pow A.val a r]
  · intro lhsElem y h
    refine ⟨1, ?_⟩
    have he : lhsElem = y := Subtype.ext (congrArg (fun t : L => (t : E)) h)
    rw [he]


end Deck

section Odd
variable [CharZero K] (k : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))]
open PaperIIExternal.DicksonQuotient
local notation "Eo" => EulerField K xi (2*k+1)
local notation "xo" => xCoordinate K xi (2*k+1)
local notation "uo" => uCoordinate K xi (2*k+1)

/-- Fixed field of the actual inversion on the concrete Kummer field.
The irreducibility instance is furnished for odd prime powers by the
already verified primePower_irreducible theorem. -/
theorem actual_euler_fixed_field (hxi : xi ≠ 0) :
    let V := eulerV (algebraMap K Eo xi) xo uo k
    let S := IntermediateField.adjoin K ({quotientZ uo,quotientW uo V k} : Set Eo)
    Module.finrank S Eo = 2 ∧
      (∀ y : Eo, eulerInvolution K xi (2*k+1) hxi y = y ↔ y ∈ S) ∧
      (quotientW uo V k)^2 =
        (quotientZ uo-2)*((PaperIIClean.Module26.D Eo (2*k+1)).eval (quotientZ uo)+
          2-4*algebraMap K Eo xi) := by
  letI : CharZero Eo := ⟨fun m n h => Nat.cast_injective (R := K)
    ((algebraMap K Eo).injective (by simpa only [map_natCast] using h))⟩
  exact euler_fixed_field_of_generators xi xo uo k (eulerInvolution K xi (2*k+1) hxi)
    hxi (xCoordinate_ne_zero K xi (2*k+1))
    (uCoordinate_ne_zero K xi (2*k+1) (by omega))
    (uCoordinate_inv_ne_self K xi (2*k+1) (by omega))
    (actual_euler_quadratic K xi (2*k+1))
    (eulerInvolution_u K xi (2*k+1) hxi)
    (eulerInvolution_x K xi (2*k+1) hxi)
    (eulerCoordinates_generate K xi (2*k+1))

end Odd
end
end PaperIIExternal.NormalizedEuler

#print axioms PaperIIExternal.NormalizedEuler.radicand_ne_zero
#print axioms PaperIIExternal.NormalizedEuler.base_denominator_ne_zero
#print axioms PaperIIExternal.NormalizedEuler.base_numerator_factor_ne_zero
#print axioms PaperIIExternal.NormalizedEuler.reciprocalX_transcendental
#print axioms PaperIIExternal.NormalizedEuler.reciprocalBase
#print axioms PaperIIExternal.NormalizedEuler.reciprocalBase_X
#print axioms PaperIIExternal.NormalizedEuler.reciprocalBase_radicand
#print axioms PaperIIExternal.NormalizedEuler.ratFunc_algHom_ext
#print axioms PaperIIExternal.NormalizedEuler.reciprocalCoefficientMap
#print axioms PaperIIExternal.NormalizedEuler.reciprocal_root_relation
#print axioms PaperIIExternal.NormalizedEuler.inversionHom
#print axioms PaperIIExternal.NormalizedEuler.inversionHom_x
#print axioms PaperIIExternal.NormalizedEuler.inversionHom_u
#print axioms PaperIIExternal.NormalizedEuler.inversionHom_square
#print axioms PaperIIExternal.NormalizedEuler.eulerInvolution
#print axioms PaperIIExternal.NormalizedEuler.eulerInvolution_x
#print axioms PaperIIExternal.NormalizedEuler.eulerInvolution_u
#print axioms PaperIIExternal.NormalizedEuler.uCoordinate_inv_ne_self
#print axioms PaperIIExternal.NormalizedEuler.actual_euler_quadratic
#print axioms PaperIIExternal.NormalizedEuler.actual_euler_fixed_field

#print axioms PaperIIExternal.NormalizedEuler.deck_root_relation
#print axioms PaperIIExternal.NormalizedEuler.deckHom
#print axioms PaperIIExternal.NormalizedEuler.deckHom_x
#print axioms PaperIIExternal.NormalizedEuler.deckHom_u
#print axioms PaperIIExternal.NormalizedEuler.deckRoot_inv
#print axioms PaperIIExternal.NormalizedEuler.deckHom_inverse_comp
#print axioms PaperIIExternal.NormalizedEuler.eulerDeck
#print axioms PaperIIExternal.NormalizedEuler.deckHom_involution_intertwines

#print axioms PaperIIExternal.NormalizedEuler.eulerHyperellipticV
#print axioms PaperIIExternal.NormalizedEuler.eulerHyperellipticV_sq
#print axioms PaperIIExternal.NormalizedEuler.deckHom_u_pow
#print axioms PaperIIExternal.NormalizedEuler.deckHom_hyperellipticV
#print axioms PaperIIExternal.NormalizedEuler.eulerChartU
#print axioms PaperIIExternal.NormalizedEuler.eulerChartV
#print axioms PaperIIExternal.NormalizedEuler.eulerChart
#print axioms PaperIIExternal.NormalizedEuler.deckHom_chartU
#print axioms PaperIIExternal.NormalizedEuler.deckHom_chartV
#print axioms PaperIIExternal.NormalizedEuler.deckHom_chart_mem
#print axioms PaperIIExternal.NormalizedEuler.eulerChartDeckHom
#print axioms PaperIIExternal.NormalizedEuler.eulerChartDeckHom_inverse_comp
#print axioms PaperIIExternal.NormalizedEuler.eulerChartDeck

#print axioms PaperIIExternal.NormalizedEuler.eulerChartOverlap
#print axioms PaperIIExternal.NormalizedEuler.eulerChart_le_overlap
#print axioms PaperIIExternal.NormalizedEuler.eulerChartOverlap_eq
#print axioms PaperIIExternal.NormalizedEuler.deckHom_overlap_mem

#print axioms PaperIIExternal.NormalizedEuler.eulerChartCoordinate
#print axioms PaperIIExternal.NormalizedEuler.eulerChartOverlap_isLocalization
