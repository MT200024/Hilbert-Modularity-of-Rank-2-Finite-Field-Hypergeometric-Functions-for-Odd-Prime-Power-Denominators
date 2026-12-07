import PaperIIClean.ExtensionClusterParity
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.NumberTheory.Padics.PadicNumbers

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
    rw [map_zpow₀, hpi, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_one]
    simpa only [Int.cast_id] using (WithZero.exp_log (w.ne_zero_iff.mpr hx))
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


/-- Every exact twin and simple-root depth in the constructed family
survives in any rational-valued extension with the same valuation
preorder and the manuscript normalization. Centre depths and the
perturbation are evaluated by the extension valuation itself. -/
theorem root_family_depths [CharZero K] (p a : ℕ) [Fact (Nat.Prime p)]
    (s : Bool) (z d : K) (F : Module31.CuspRootFamily w p a s z d)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hd : d ≠ 0)
    (h : w.IsEquiv (u.comap f)) (hs : Function.Surjective w)
    (hpv : WithZero.log (w (p : K)) ≠ 0)
    (hn : -WithZero.log (u (f (p : K))) = 1) :
    (∀ i : Fin (p^a/2), ∀ b : Bool,
      -WithZero.log (u (f (F.roots (some (i,b))) - Module31.centre s (f z) i.val)) =
        (-WithZero.log (u (f d))-2*(a : ℚ)+
          2*(-WithZero.log (u (1-(f z)^(i.val+1)))))/2) ∧
    (∀ i : Fin (p^a/2),
      -WithZero.log (u (f (F.roots (some (i,true))) - f (F.roots (some (i,false))))) =
        (-WithZero.log (u (f d))-2*(a : ℚ)+
          2*(-WithZero.log (u (1-(f z)^(i.val+1)))))/2) ∧
    -WithZero.log (u (f (F.roots none) - Module31.endpoint E s)) =
      -WithZero.log (u (f d))-2*(a : ℚ) := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hD := normalized_depth_transport w f u h hs (p : K) d hd hp0 hpv hn
  have hC (i : Fin (p^a/2)) :
      -WithZero.log (u (1-(f z)^(i.val+1))) =
        Module25.vnorm w p (1-z^(i.val+1)) := by
    obtain ⟨hi,hh⟩ := Module28.half_index (ho.pow : Odd (p^a))
      (Finset.mem_range.mpr i.isLt)
    have hne := Module25.indexed_root_ne_one hz hi hh
    have he : (1-z^(i.val+1) : K) ≠ 0 := sub_ne_zero.mpr hne.symm
    have ht := normalized_depth_transport w f u h hs (p : K)
      (1-z^(i.val+1)) he hp0 hpv hn
    simpa only [map_sub,map_one,map_pow,Module25.vnorm] using ht
  refine ⟨?_,?_,?_⟩
  · intro i b
    rw [← Module31.centre_map f s z i.val]
    have hne : F.roots (some (i,b)) ≠ Module31.centre s z i.val :=
      F.displacement_ne (some (i,b))
    rw [difference_depth_transport w f u h hs (p : K) _ _ hne hp0 hpv hn,
      hD,hC]
    change Module25.vnorm w p (F.roots (some (i,b))-Module31.centre s z i.val) = _
    exact F.twin_depth i b
  · intro i
    have hne : F.roots (some (i,true)) ≠ F.roots (some (i,false)) := by
      intro he
      have hb := F.injective he
      simp at hb
    rw [difference_depth_transport w f u h hs (p : K) _ _ hne hp0 hpv hn,
      hD,hC]
    change Module25.vnorm w p (F.roots (some (i,true))-F.roots (some (i,false))) = _
    exact F.pair_depth i
  · rw [← Module31.endpoint_map f s]
    have hne : F.roots none ≠ Module31.endpoint K s := F.displacement_ne none
    rw [difference_depth_transport w f u h hs (p : K) _ _ hne hp0 hpv hn,hD]
    exact F.simple_depth

/-- The complete labelled root set is still exhaustive after mapping
to an arbitrary extension. The fixed root is kept separate. -/
theorem root_family_extension_exhaustion [CharZero K]
    (p a : ℕ) (s : Bool) (z d : K)
    (F : Module31.CuspRootFamily w p a s z d)
    (ho : Odd (p^a)) (h2 : ∀ l, F.roots l ≠ 2) (x : E) :
    ((Module31.cuspPolynomial (p^a) s d).map f).eval x = 0 ↔
      ∃ l, f (F.roots l) = x := by
  classical
  let Q := Module31.cuspPolynomial (p^a) s d
  have hfull : ((Module35.fullBranchPolynomial p a s d).map f).eval x = 0 ↔
      ∃ y ∈ Module35.branchRoots w p a s z d F, f y = x :=
    Module35.full_branch_extension_exhaustion w p a s z d F f ho h2 x
  constructor
  · intro hx
    have hne : x ≠ f 2 := by
      intro he
      subst x
      have hQ : Q.eval 2 = 0 := by
        apply f.injective
        rw [← Polynomial.eval_map_apply, map_zero]
        exact hx
      obtain ⟨l,hl⟩ := (F.exhaust 2).mp hQ
      exact h2 l hl
    have hf : ((Module35.fullBranchPolynomial p a s d).map f).eval x = 0 := by
      rw [Module35.fullBranchPolynomial,Polynomial.map_mul,Polynomial.eval_mul,hx,mul_zero]
    obtain ⟨y,hy,hfx⟩ := hfull.mp hf
    unfold Module35.branchRoots at hy
    rcases Finset.mem_insert.mp hy with he | he
    · exact (hne (hfx.symm.trans (congrArg f he))).elim
    · obtain ⟨l,_,hl⟩ := Finset.mem_image.mp he
      exact ⟨l,(congrArg f hl).trans hfx⟩
  · rintro ⟨l,rfl⟩
    have hQ := (F.exhaust (F.roots l)).mpr ⟨l,rfl⟩
    rw [Polynomial.eval_map_apply,hQ,map_zero]


/-- A mapped twin disc contains exactly the two specified roots. Root
exhaustion and equivalence of the valuations prove the exclusion of
every other root, including roots in an arbitrary extension field. -/
theorem root_family_twin_disc [CharZero K]
    (p a : ℕ) (s : Bool) (z d : K)
    (F : Module31.CuspRootFamily w p a s z d)
    (ho : Odd (p^a)) (h2 : ∀ l, F.roots l ≠ 2)
    (h : w.IsEquiv (u.comap f)) (i : Fin (p^a/2)) (x : E)
    (hx : ((Module31.cuspPolynomial (p^a) s d).map f).eval x = 0)
    (hdisc : u (x - Module31.centre s (f z) i.val) ≤
      u (f (F.roots (some (i,true))) - Module31.centre s (f z) i.val)) :
    x = f (F.roots (some (i,true))) ∨ x = f (F.roots (some (i,false))) := by
  obtain ⟨l,rfl⟩ := (root_family_extension_exhaustion w f p a s z d F ho h2 x).mp hx
  rw [← Module31.centre_map f s z i.val, ← map_sub, ← map_sub] at hdisc
  have hb : w (F.roots l-Module31.centre s z i.val) ≤
      w (F.roots (some (i,true))-Module31.centre s z i.val) :=
    h.le_iff_le.mpr hdisc
  rcases F.twin_disc i (F.roots l) ((F.exhaust (F.roots l)).mpr ⟨l,rfl⟩) hb with he | he
  · exact Or.inl (congrArg f he)
  · exact Or.inr (congrArg f he)

/-- Cross-block separation survives in the normalized extension. -/
theorem root_family_cross_depth [CharZero K] (p a : ℕ)
    [Fact (Nat.Prime p)] (s : Bool) (z d : K)
    (F : Module31.CuspRootFamily w p a s z d)
    (h : w.IsEquiv (u.comap f)) (hs : Function.Surjective w)
    (hpv : WithZero.log (w (p : K)) ≠ 0)
    (hn : -WithZero.log (u (f (p : K))) = 1)
    (l l' : Module31.RootLabel (p^a/2))
    (hl : Module31.rootBlock l ≠ Module31.rootBlock l') :
    -WithZero.log (u (f (F.roots l)-f (F.roots l'))) ≤ 2/((p : ℚ)-1) := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hne : F.roots l ≠ F.roots l' := fun he => hl (congrArg Module31.rootBlock (F.injective he))
  rw [difference_depth_transport w f u h hs (p : K) _ _ hne hp0 hpv hn]
  exact (F.cross_depth l l' hl).2

/-- The exceptional fixed root is separate at the negative cusp and
has the specified distances at the positive cusp, in the extension. -/
theorem root_family_fixed_depth [CharZero K] (p a : ℕ)
    [Fact (Nat.Prime p)] (s : Bool) (z d : K)
    (F : Module31.CuspRootFamily w p a s z d)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    (h : w.IsEquiv (u.comap f)) (hs : Function.Surjective w)
    (hpv : WithZero.log (w (p : K)) ≠ 0)
    (hn : -WithZero.log (u (f (p : K))) = 1) :
    (∀ l, f (F.roots l) ≠ (2 : E)) ∧
    (s = false → ∀ l, -WithZero.log (u (f (F.roots l)-2)) = 0) ∧
    (s = true → -WithZero.log (u (f (F.roots none)-2)) =
      Module25.vnorm w p d-2*(a : ℚ) ∧
      ∀ i : Fin (p^a/2), ∀ b : Bool,
        -WithZero.log (u (f (F.roots (some (i,b)))-2)) =
          Module31.centreDepth w p z i.val) := by
  have hf := Module35.fixed_root_data w p a s z d F hz ho hpv
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have ht (l : Module31.RootLabel (p^a/2)) :
      -WithZero.log (u (f (F.roots l)-2)) = Module25.vnorm w p (F.roots l-2) := by
    simpa only [map_ofNat, Module25.vnorm] using
      difference_depth_transport w f u h hs (p : K) (F.roots l) 2 (hf.1 l) hp0 hpv hn
  refine ⟨?_,?_,?_⟩
  · intro l he
    apply hf.1 l
    apply f.injective
    simpa only [map_ofNat] using he
  · intro he l
    rw [ht]
    unfold Module25.vnorm Module23.normalizedOrder
    rw [hf.2.1 he l]
    simp
  · intro he
    constructor
    · rw [ht]
      exact (hf.2.2 he).1
    · intro i b
      rw [ht]
      exact (hf.2.2 he).2 i b

end
end PaperIIClean.Manuscript.CuspValuationTransport

#print axioms PaperIIClean.Manuscript.CuspValuationTransport.log_proportional
#print axioms PaperIIClean.Manuscript.CuspValuationTransport.normalized_depth_transport
#print axioms PaperIIClean.Manuscript.CuspValuationTransport.difference_depth_transport

#print axioms PaperIIClean.Manuscript.CuspValuationTransport.root_family_depths
#print axioms PaperIIClean.Manuscript.CuspValuationTransport.root_family_extension_exhaustion

#print axioms PaperIIClean.Manuscript.CuspValuationTransport.root_family_twin_disc
#print axioms PaperIIClean.Manuscript.CuspValuationTransport.root_family_cross_depth
#print axioms PaperIIClean.Manuscript.CuspValuationTransport.root_family_fixed_depth


/-! Construct the normalized rational-valued valuation from the
discrete completion valuation, rather than assuming its existence.
The later extension to the prescribed algebraic closure is separate. -/
namespace PaperIIClean.Manuscript.CuspValuationTransport
open WithZero
noncomputable section

def additiveScale (c : ℚ) : ℤ →+ ℚ where
  toFun n := (n : ℚ)*c
  map_zero' := by simp
  map_add' m n := by push_cast; ring

def scaleValues (c : ℚ) : ℤᵐ⁰ →*₀ ℚᵐ⁰ :=
  WithZero.map' (additiveScale c).toMultiplicative

theorem scaleValues_exp (c : ℚ) (n : ℤ) :
    scaleValues c (WithZero.exp n) = WithZero.exp ((n : ℚ)*c) := by
  rfl

theorem scaleValues_strictMono (c : ℚ) (hc : 0 < c) :
    StrictMono (scaleValues c) := by
  intro a b hab
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (show 0 ≤ a from zero_le) hab)
  by_cases ha : a = 0
  · rw [ha,map_zero,← WithZero.exp_log hb,scaleValues_exp]
    exact pos_iff_ne_zero.mpr WithZero.exp_ne_zero
  · have hlog := (WithZero.log_lt_log ha hb).mpr hab
    rw [← WithZero.exp_log ha,← WithZero.exp_log hb,
      scaleValues_exp,scaleValues_exp]
    apply (WithZero.log_lt_log WithZero.exp_ne_zero WithZero.exp_ne_zero).mp
    simp only [WithZero.log_exp]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hlog) hc

variable {K : Type*} [Field K]

def rescaledValuation (w : Valuation K ℤᵐ⁰) (c : ℚ) (hc : 0 < c) :
    Valuation K ℚᵐ⁰ :=
  Valuation.map
    { toMonoidWithZeroHom := scaleValues c
      monotone' := (scaleValues_strictMono c hc).monotone } w

theorem rescaledValuation_equiv (w : Valuation K ℤᵐ⁰)
    (c : ℚ) (hc : 0 < c) :
    w.IsEquiv (rescaledValuation w c hc) := by
  intro x y
  change w x ≤ w y ↔ scaleValues c (w x) ≤ scaleValues c (w y)
  exact (scaleValues_strictMono c hc).le_iff_le.symm

theorem rescaledValuation_log (w : Valuation K ℤᵐ⁰)
    (c : ℚ) (hc : 0 < c) {x : K} (hx : x ≠ 0) :
    WithZero.log (rescaledValuation w c hc x) = ((WithZero.log (w x) : ℤ) : ℚ)*c := by
  change WithZero.log (scaleValues c (w x)) = _
  conv_lhs => rw [← WithZero.exp_log (w.ne_zero_iff.mpr hx),scaleValues_exp,WithZero.log_exp]

/-- The normalized valuation exists on the actual discrete field.
Its value on the designated prime is one in additive notation. -/
theorem exists_normalized_rational_valuation (w : Valuation K ℤᵐ⁰)
    (pi : K) (hpi : pi ≠ 0) (hsmall : w pi < 1) :
    ∃ u : Valuation K ℚᵐ⁰, w.IsEquiv u ∧
      -WithZero.log (u pi) = 1 ∧
      ∀ x : K, x ≠ 0 →
        -WithZero.log (u x) = Module23.normalizedOrder (w pi) (w x) := by
  have hl := (WithZero.log_lt_log (w.ne_zero_iff.mpr hpi) one_ne_zero).mpr hsmall
  rw [WithZero.log_one] at hl
  have hq : ((WithZero.log (w pi) : ℤ) : ℚ) < 0 := by exact_mod_cast hl
  let c : ℚ := -1/((WithZero.log (w pi) : ℤ) : ℚ)
  have hc : 0 < c := div_pos_of_neg_of_neg (by norm_num) hq
  let u := rescaledValuation w c hc
  refine ⟨u,rescaledValuation_equiv w c hc,?_,?_⟩
  · change -WithZero.log (rescaledValuation w c hc pi) = 1
    rw [rescaledValuation_log w c hc hpi]
    dsimp [c]
    field_simp [ne_of_lt hq]
  · intro x hx
    change -WithZero.log (rescaledValuation w c hc x) = _
    rw [rescaledValuation_log w c hc hx]
    unfold Module23.normalizedOrder
    dsimp [c]
    ring

end
end PaperIIClean.Manuscript.CuspValuationTransport
#print axioms PaperIIClean.Manuscript.CuspValuationTransport.exists_normalized_rational_valuation


/-! Uniqueness of the normalized rational valuation on an algebraic
extension of the p-adic field. Convert to multiplicative real absolute
values and apply Mathlib's spectral-norm uniqueness theorem. Only
agreement on Q_p (the prescribed base valuation) is required. -/
namespace PaperIIClean.Manuscript.CuspValuationTransport
open WithZero
noncomputable section

def realValue (b : ℝ) (x : ℚᵐ⁰) : ℝ :=
  if x = 0 then 0 else b ^ ((WithZero.log x : ℚ) : ℝ)

theorem realValue_nonneg (b : ℝ) (hb : 1 < b) (x : ℚᵐ⁰) :
    0 ≤ realValue b x := by
  unfold realValue
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (by linarith) _

theorem realValue_strictMono (b : ℝ) (hb : 1 < b) :
    StrictMono (realValue b) := by
  intro x y hxy
  have hy : y ≠ 0 := ne_of_gt (lt_of_le_of_lt (show 0 ≤ x from zero_le) hxy)
  by_cases hx : x = 0
  · simp only [realValue,hx,if_true,hy,if_false]
    exact Real.rpow_pos_of_pos (by linarith) _
  · simp only [realValue,hx,hy,if_false]
    apply Real.rpow_lt_rpow_of_exponent_lt hb
    exact_mod_cast (WithZero.log_lt_log hx hy).mpr hxy

def realValueHom (b : ℝ) (hb : 1 < b) : ℚᵐ⁰ →*₀ ℝ where
  toFun := realValue b
  map_zero' := by simp [realValue]
  map_one' := by simp [realValue]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx,realValue]
    by_cases hy : y = 0
    · simp [hy,realValue]
    rw [realValue,if_neg (mul_ne_zero hx hy),WithZero.log_mul hx hy]
    push_cast
    rw [Real.rpow_add (by linarith : 0 < b)]
    simp [realValue,hx,hy]

def valuationRealAbsoluteValue {M : Type*} [Field M]
    (v : Valuation M ℚᵐ⁰) (b : ℝ) (hb : 1 < b) : AbsoluteValue M ℝ where
  toFun x := realValue b (v x)
  map_mul' x y := by
    change realValueHom b hb (v (x*y)) = _
    rw [map_mul,map_mul]
    rfl
  nonneg' x := realValue_nonneg b hb (v x)
  eq_zero' x := by
    change realValue b (v x) = realValue b 0 ↔ x = 0
    rw [(realValue_strictMono b hb).injective.eq_iff,v.zero_iff]
  add_le' x y := by
    have h := (realValue_strictMono b hb).monotone (v.map_add x y)
    have hx := realValue_nonneg b hb (v x)
    have hy := realValue_nonneg b hb (v y)
    change realValue b (v (x+y)) ≤ realValue b (v x) + realValue b (v y)
    rcases le_total (v x) (v y) with hxy | hyx
    · rw [max_eq_right hxy] at h
      linarith
    · rw [max_eq_left hyx] at h
      linarith

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {M : Type*} [Field M] [Algebra ℚ_[p] M]
  [Algebra.IsAlgebraic ℚ_[p] M]

theorem normalized_padic_restriction_log
    (v : Valuation M ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (v.comap (algebraMap ℚ_[p] M)))
    (hn : -WithZero.log (v (p : M)) = 1)
    (x : ℚ_[p]) (hx : x ≠ 0) :
    WithZero.log (v (algebraMap ℚ_[p] M x)) =
      (WithZero.log (Padic.mulValuation x) : ℤ) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have hpv : Padic.mulValuation (p : ℚ_[p]) = WithZero.exp (-1 : ℤ) := by
    simp [Padic.mulValuation,hp0,Padic.valuation_p]
  have hpi : Padic.mulValuation ((p : ℚ_[p])⁻¹) = WithZero.exp (1 : ℤ) := by
    rw [map_inv₀,hpv,← WithZero.exp_neg]
    norm_num
  have hlog := log_proportional (Padic.mulValuation (p := p))
    (algebraMap ℚ_[p] M) v hbase ((p : ℚ_[p])⁻¹) hpi x hx
  have hunit : WithZero.log (v (algebraMap ℚ_[p] M ((p : ℚ_[p])⁻¹))) = 1 := by
    rw [map_inv₀,map_natCast,map_inv₀,WithZero.log_inv]
    exact hn
  rw [hunit,mul_one] at hlog
  exact hlog

theorem normalized_padic_absolute_value_extends
    (v : Valuation M ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (v.comap (algebraMap ℚ_[p] M)))
    (hn : -WithZero.log (v (p : M)) = 1)
    (x : ℚ_[p]) :
    valuationRealAbsoluteValue v (p : ℝ)
      (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt) (algebraMap ℚ_[p] M x) = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hne : v (algebraMap ℚ_[p] M x) ≠ 0 :=
    v.ne_zero_iff.mpr ((map_ne_zero (algebraMap ℚ_[p] M)).mpr hx)
  change realValue (p : ℝ) (v (algebraMap ℚ_[p] M x)) = ‖x‖
  rw [realValue,if_neg hne,normalized_padic_restriction_log v hbase hn x hx,
    Rat.cast_intCast,Real.rpow_intCast,Padic.norm_eq_zpow_log_mulValuation hx]

theorem normalized_padic_valuation_unique
    (v u : Valuation M ℚᵐ⁰)
    (hv : (Padic.mulValuation (p := p)).IsEquiv
      (v.comap (algebraMap ℚ_[p] M)))
    (hu : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap ℚ_[p] M)))
    (hnv : -WithZero.log (v (p : M)) = 1)
    (hnu : -WithZero.log (u (p : M)) = 1) :
    v = u := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  let A := valuationRealAbsoluteValue v (p : ℝ) hp
  let B := valuationRealAbsoluteValue u (p : ℝ) hp
  apply Valuation.ext
  intro x
  apply (realValue_strictMono (p : ℝ) hp).injective
  change A x = B x
  have ha := spectralNorm_unique_field_norm_ext
    (f := A) (normalized_padic_absolute_value_extends v hv hnv) x
  have hb := spectralNorm_unique_field_norm_ext
    (f := B) (normalized_padic_absolute_value_extends u hu hnu) x
  exact ha.trans hb.symm

end
end PaperIIClean.Manuscript.CuspValuationTransport
#print axioms PaperIIClean.Manuscript.CuspValuationTransport.normalized_padic_valuation_unique
