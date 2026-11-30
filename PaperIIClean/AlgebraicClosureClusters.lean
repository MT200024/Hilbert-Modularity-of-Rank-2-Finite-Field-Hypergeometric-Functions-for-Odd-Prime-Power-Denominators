import PaperIIClean.ExtensionClusterParity
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Existence of an extending valuation and transport to the algebraic closure.
Use the local-ring domination theorem of Mathlib, not an assumed value-group
embedding. The resulting valuation is equivalent on the original field;
no assertion of a prescribed rational-valued normalization on the closure
or of the geometric reduction theorem is made. -/
namespace PaperIIClean.Module39
open WithZero NumberField IsDedekindDomain
noncomputable section

section Extend
variable {K E Γ : Type*} [Field K] [Field E]
variable [LinearOrderedCommGroupWithZero Γ]
variable (w : Valuation K Γ) (f : K →+* E)

/-- A valuation ring of the extension field whose valuation restricts to
one equivalent to the given valuation. -/
theorem exists_extension_ring :
    ∃ A : ValuationSubring E, w.IsEquiv (A.valuation.comap f) := by
  let g : w.valuationSubring →+* E := f.comp (algebraMap w.valuationSubring K)
  obtain ⟨A,hA,hlocal⟩ := IsLocalRing.exists_factor_valuationRing g
  let j : w.valuationSubring →+* A := g.codRestrict A.toSubring hA
  letI : IsLocalHom j := hlocal
  have hunit (x : K) (hx : w x ≤ 1) :
      A.valuation (f x) = 1 ↔ w x = 1 := by
    let t : w.valuationSubring := ⟨x,hx⟩
    change A.valuation ((j t : A) : E) = 1 ↔
      w (algebraMap w.valuationSubring K t) = 1
    rw [← A.valuation_eq_one_iff,
      ← (Valuation.valuationSubring.integers w).isUnit_iff_valuation_eq_one]
    exact ⟨fun h => IsUnit.of_map j t h,fun h => h.map j⟩
  refine ⟨A,Valuation.isEquiv_iff_val_eq_one.mpr ?_⟩
  intro x
  change w x = 1 ↔ A.valuation (f x) = 1
  by_cases hx : w x ≤ 1
  · exact (hunit x hx).symm
  · have hi := (w.val_le_one_or_val_inv_le_one x).resolve_left hx
    simpa only [map_inv₀,inv_eq_one] using (hunit x⁻¹ hi).symm

variable {Δ : Type*} [LinearOrderedCommGroupWithZero Δ]
variable (u : Valuation E Δ) (hs : Function.Surjective w)

/-- For a surjective valuation, the value-group comparison can be defined
on every value by choosing a representative. -/
def valueTransport (γ : Γ) : Δ := u (f (Classical.choose (hs γ)))

theorem valueTransport_spec (h : w.IsEquiv (u.comap f)) (x : K) :
    valueTransport w f u hs (w x) = u (f x) := by
  exact h.eq_iff.mp (Classical.choose_spec (hs (w x)))

theorem valueTransport_strictMono (h : w.IsEquiv (u.comap f)) :
    StrictMono (valueTransport w f u hs) := by
  intro a b hab
  change u (f (Classical.choose (hs a))) < u (f (Classical.choose (hs b)))
  apply h.lt_iff_lt.mp
  rw [Classical.choose_spec (hs a),Classical.choose_spec (hs b)]
  exact hab

end Extend

section Closure
variable {K : Type*} [Field K]
variable (w : Valuation K ℤᵐ⁰) (hs : Function.Surjective w)
local notation "E" => AlgebraicClosure K
local notation "f" => algebraMap K E
local instance : DecidableEq K := Classical.decEq K
local instance : DecidableEq E := Classical.decEq E
variable (R : Finset K) (mate : K → K) (δ : ℤᵐ⁰)

include hs in
/-- Construct an actual extending valuation on the algebraic closure,
with the separated pairing and the odd-child bound for arbitrary discs
in that closure. The hypotheses describe a finite pairing in the original
field, not a geometric assertion about the closure. -/
theorem algebraic_closure_cluster_bound
    (h : Module34.Pairing w R mate δ)
    (hfixed : (R.filter (fun x => mate x = x)).card ≤ 2) :
    ∃ A : ValuationSubring E,
      w.IsEquiv (A.valuation.comap f) ∧
      ∀ (P : Finset E), Module34.IsCluster A.valuation (R.image f) P →
        ∀ (children : Finset (Finset E)),
          (∀ C ∈ children, Module34.IsChild A.valuation (R.image f) P C) →
          (children.filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  obtain ⟨A,hA⟩ := exists_extension_ring w f
  refine ⟨A,hA,?_⟩
  intro P hP children hc
  let e := valueTransport w f A.valuation hs
  have he : StrictMono e := valueTransport_strictMono w f A.valuation hs hA
  have hval : ∀ x : K, A.valuation (f x) = e (w x) :=
    fun x => (valueTransport_spec w f A.valuation hs hA x).symm
  exact Module37.image_odd_children f w A.valuation R mate e he hval δ h hfixed hP children hc

end Closure

section Completion
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
variable (v : HeightOneSpectrum (𝓞 K))

/-- The actual discrete valuation on the constructed completion is
surjective, so the comparison map requires no additional hypothesis. -/
theorem completion_valuation_surjective :
    Function.Surjective (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) :=
  HeightOneSpectrum.valuedAdicCompletion_surjective K v

end Completion
end
end PaperIIClean.Module39


/-! Exact normalized depth transport to a rational-valued extension.
This strengthens the existing order-only transport and is applicable
to the actual surjective completion valuations. -/
namespace PaperIIClean.Manuscript.CuspValuationTransport
open WithZero
noncomputable section
variable {K E : Type*} [Field K] [Field E]
variable (w : Valuation K ℤᵐ⁰) (f : K →+* E)
variable (u : Valuation E ℚᵐ⁰)

/-- On a discrete valued field every nonzero element has a value which
is an integral power of the value of a chosen generator. An equivalent
rational valuation therefore has proportional logarithms. -/
theorem log_proportional (h : w.IsEquiv (u.comap f))
    (pi : K) (hpi : w pi = WithZero.exp (1 : ℤ))
    (x : K) (hx : x ≠ 0) :
    WithZero.log (u (f x)) =
      ((WithZero.log (w x) : ℤ) : ℚ) * WithZero.log (u (f pi)) := by
  have hw : w (pi ^ WithZero.log (w x)) = w x := by
    rw [map_zpow₀, hpi, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_one,
      WithZero.exp_log (w.ne_zero_iff.mpr hx)]
  have hu : u (f (pi ^ WithZero.log (w x))) = u (f x) := h.eq_iff.mp hw
  rw [map_zpow₀, map_zpow₀] at hu
  have hl := congrArg (WithZero.log : ℚᵐ⁰ → ℚ) hu
  rw [WithZero.log_zpow, zsmul_eq_mul] at hl
  exact hl.symm

/-- Exact comparison of the normalized additive orders on nonzero
elements. No assumption of equality of the two value groups is used. -/
theorem normalized_depth_transport (h : w.IsEquiv (u.comap f))
    (hs : Function.Surjective w) (p x : K) (hx : x ≠ 0) (hp : p ≠ 0)
    (hpv : WithZero.log (w p) ≠ 0)
    (hn : -WithZero.log (u (f p)) = 1) :
    -WithZero.log (u (f x)) = Module23.normalizedOrder (w p) (w x) := by
  obtain ⟨pi,hpi⟩ := hs (WithZero.exp (1 : ℤ))
  have hxlog := log_proportional w f u h pi hpi x hx
  have hplog := log_proportional w f u h pi hpi p hp
  have hpq : ((WithZero.log (w p) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hpv
  unfold Module23.normalizedOrder
  apply (eq_div_iff hpq).2
  rw [hxlog]
  calc
    -(((WithZero.log (w x) : ℤ) : ℚ) * WithZero.log (u (f pi))) *
        ((WithZero.log (w p) : ℤ) : ℚ) =
      ((WithZero.log (w x) : ℤ) : ℚ) *
        -(((WithZero.log (w p) : ℤ) : ℚ) * WithZero.log (u (f pi))) := by ring
    _ = ((WithZero.log (w x) : ℤ) : ℚ) := by rw [← hplog, hn, mul_one]

/-- Transport the exact order of a difference, as required by the twin
and singleton depth identities. -/
theorem difference_depth_transport (h : w.IsEquiv (u.comap f))
    (hs : Function.Surjective w) (p x y : K) (hxy : x ≠ y) (hp : p ≠ 0)
    (hpv : WithZero.log (w p) ≠ 0)
    (hn : -WithZero.log (u (f p)) = 1) :
    -WithZero.log (u (f x - f y)) =
      Module23.normalizedOrder (w p) (w (x-y)) := by
  rw [← map_sub]
  exact normalized_depth_transport w f u h hs p (x-y) (sub_ne_zero.mpr hxy) hp hpv hn

end
end PaperIIClean.Manuscript.CuspValuationTransport

#print axioms PaperIIClean.Manuscript.CuspValuationTransport.log_proportional
#print axioms PaperIIClean.Manuscript.CuspValuationTransport.normalized_depth_transport
#print axioms PaperIIClean.Manuscript.CuspValuationTransport.difference_depth_transport
