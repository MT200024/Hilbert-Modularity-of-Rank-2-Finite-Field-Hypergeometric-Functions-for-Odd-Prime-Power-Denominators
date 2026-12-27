import Prop15CyclicTransfer
import Mathlib.CategoryTheory.Preadditive.Basic
import StacksFrontier.AlgebraicGeometry.Curves.FunctionFieldCategories
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Proposition 15: construct the global normal projective Euler model
from the actual Kummer field, and transport the already checked
involution and cyclic quotient to scheme morphisms. The comparison
with the existing glued Dickson model and Picard transfer are separate
obligations; no equality on Jacobians is assumed here. -/
namespace PaperIIExternal.NormalizedEuler
open AlgebraicGeometry CategoryTheory Polynomial
noncomputable section
universe u
set_option maxHeartbeats 8000000

variable (K : Type u) [Field K] (xi : K)

theorem eulerField_essFiniteType (N : ℕ) :
    Algebra.EssFiniteType K (EulerField K xi N) := by
  letI : Algebra.EssFiniteType (Polynomial K) (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Polynomial K))
  letI : Algebra.EssFiniteType K (RatFunc K) :=
    Algebra.EssFiniteType.comp K (Polynomial K) (RatFunc K)
  letI : Algebra.EssFiniteType (RatFunc K) (EulerField K xi N) := by
    infer_instance
  exact Algebra.EssFiniteType.comp K (RatFunc K) _

theorem eulerField_trdeg (N : ℕ) (hN : N ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi N))] :
    Algebra.trdeg K (EulerField K xi N) = 1 := by
  letI : Algebra.IsAlgebraic (Polynomial K) (RatFunc K) :=
    IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors (Polynomial K))
  have hm : (kummerPolynomial K xi N).Monic := by
    unfold kummerPolynomial
    exact Polynomial.monic_X_pow_sub_C _ hN
  letI : Module.Finite (RatFunc K) (EulerField K xi N) := hm.finite_adjoinRoot
  letI : Algebra.IsAlgebraic (RatFunc K) (EulerField K xi N) := inferInstance
  have hR : IsTranscendenceBasis K
      (fun _ : PUnit.{u+1} => (Polynomial.X : Polynomial K)) :=
    IsTranscendenceBasis.polynomial PUnit.{u+1} K
  have hF : IsTranscendenceBasis K
      (algebraMap (Polynomial K) (RatFunc K) ∘
        (fun _ : PUnit.{u+1} => (Polynomial.X : Polynomial K))) :=
    hR.algebraMap_comp
  have hE : IsTranscendenceBasis K
      (algebraMap (RatFunc K) (EulerField K xi N) ∘
        (algebraMap (Polynomial K) (RatFunc K) ∘
          (fun _ : PUnit.{u+1} => (Polynomial.X : Polynomial K)))) :=
    hF.algebraMap_comp
  simpa using hE.cardinalMk_eq_trdeg.symm

def eulerFieldObject (N : ℕ) (hN : N ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi N))] :
    FinitelyGeneratedFieldExtensionTrdegOne K :=
  ⟨⟨CommAlgCat.of K (EulerField K xi N),
     ⟨Field.toIsField _, eulerField_essFiniteType K xi N⟩⟩,
    eulerField_trdeg K xi N hN⟩

def eulerProjectiveEquiv :
    NormalProjectiveCurve K ≌ (FinitelyGeneratedFieldExtensionTrdegOne K)ᵒᵖ :=
  (normalProjectiveCurveEquivalenceCurve K).trans
    (curveEquivalenceFinitelyGeneratedFieldExtensionTrdegOneOpposite K)

def eulerProjectiveCurve (N : ℕ) (hN : N ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi N))] : NormalProjectiveCurve K :=
  (eulerProjectiveEquiv K).inverse.obj (Opposite.op (eulerFieldObject K xi N hN))

/-- The actual projective curve has the prescribed Kummer field, as an
object of the function-field anti-equivalence. -/
def eulerProjectiveFieldIso (N : ℕ) (hN : N ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi N))] :
    (eulerProjectiveEquiv K).functor.obj (eulerProjectiveCurve K xi N hN) ≅
      Opposite.op (eulerFieldObject K xi N hN) :=
  (eulerProjectiveEquiv K).counitIso.app _

def eulerFieldHom (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    [Fact (Irreducible (kummerPolynomial K xi m))]
    (f : EulerField K xi n →ₐ[K] EulerField K xi m) :
    eulerFieldObject K xi n hn ⟶ eulerFieldObject K xi m hm :=
  ObjectProperty.homMk (ObjectProperty.homMk (CommAlgCat.ofHom f))

def eulerCurveHom (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    [Fact (Irreducible (kummerPolynomial K xi m))]
    (f : EulerField K xi n →ₐ[K] EulerField K xi m) :
    eulerProjectiveCurve K xi m hm ⟶ eulerProjectiveCurve K xi n hn :=
  (eulerProjectiveEquiv K).inverse.map (eulerFieldHom K xi n m hn hm f).op

/-- Under the canonical function-field identification, the actual
projective morphism induces the specified opposite field map.
This is counit naturality, not an assumed comparison. -/
theorem eulerCurveHom_fieldIso_naturality
    (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    [Fact (Irreducible (kummerPolynomial K xi m))]
    (f : EulerField K xi n →ₐ[K] EulerField K xi m) :
    (eulerProjectiveEquiv K).functor.map
        (eulerCurveHom K xi n m hn hm f) ≫
      (eulerProjectiveFieldIso K xi n hn).hom =
    (eulerProjectiveFieldIso K xi m hm).hom ≫
      (eulerFieldHom K xi n m hn hm f).op := by
  exact (eulerProjectiveEquiv K).counitIso.hom.naturality
    (eulerFieldHom K xi n m hn hm f).op

theorem eulerCurveHom_id (n : ℕ) (hn : n ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))] :
    eulerCurveHom K xi n n hn hn (AlgHom.id K _) =
      𝟙 (eulerProjectiveCurve K xi n hn) := by
  have h : eulerFieldHom K xi n n hn hn (AlgHom.id K _) =
      𝟙 (eulerFieldObject K xi n hn) := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    rfl
  unfold eulerCurveHom eulerProjectiveCurve
  simp [h]

theorem eulerCurveHom_comp (n m l : ℕ)
    (hn : n ≠ 0) (hm : m ≠ 0) (hl : l ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    [Fact (Irreducible (kummerPolynomial K xi m))]
    [Fact (Irreducible (kummerPolynomial K xi l))]
    (f : EulerField K xi n →ₐ[K] EulerField K xi m)
    (g : EulerField K xi m →ₐ[K] EulerField K xi l) :
    eulerCurveHom K xi m l hm hl g ≫ eulerCurveHom K xi n m hn hm f =
      eulerCurveHom K xi n l hn hl (g.comp f) := by
  have h : eulerFieldHom K xi n m hn hm f ≫ eulerFieldHom K xi m l hm hl g =
      eulerFieldHom K xi n l hn hl (g.comp f) := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    rfl
  unfold eulerCurveHom eulerProjectiveCurve
  rw [← Functor.map_comp, ← h] <;> rfl

def eulerOldCurveMap (n p : ℕ) (hn : n ≠ 0) (hp : p ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    [Fact (Irreducible (kummerPolynomial K xi (n*p)))] :
    eulerProjectiveCurve K xi (n*p) (mul_ne_zero hn hp) ⟶
      eulerProjectiveCurve K xi n hn :=
  eulerCurveHom K xi n (n*p) hn (mul_ne_zero hn hp) (oldPull K xi n p)

def eulerInvolutionCurveMap (n : ℕ) (hn : n ≠ 0) (hxi : xi ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))] :
    eulerProjectiveCurve K xi n hn ⟶ eulerProjectiveCurve K xi n hn :=
  eulerCurveHom K xi n n hn hn (inversionHom K xi n hxi)

theorem eulerInvolutionCurveMap_square (n : ℕ) (hn : n ≠ 0) (hxi : xi ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))] :
    eulerInvolutionCurveMap K xi n hn hxi ≫ eulerInvolutionCurveMap K xi n hn hxi =
      𝟙 (eulerProjectiveCurve K xi n hn) := by
  unfold eulerInvolutionCurveMap
  rw [eulerCurveHom_comp, inversionHom_square, eulerCurveHom_id]

theorem eulerOldCurveMap_involution_commutes (n p : ℕ) (hn : n ≠ 0)
    (hp : p ≠ 0) (hxi : xi ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    [Fact (Irreducible (kummerPolynomial K xi (n*p)))] :
    eulerInvolutionCurveMap K xi (n*p) (mul_ne_zero hn hp) hxi ≫
        eulerOldCurveMap K xi n p hn hp =
      eulerOldCurveMap K xi n p hn hp ≫ eulerInvolutionCurveMap K xi n hn hxi := by
  unfold eulerOldCurveMap eulerInvolutionCurveMap
  rw [eulerCurveHom_comp, eulerCurveHom_comp, oldPull_inversion]

def eulerCyclicDeckCurveMap (n p : ℕ) (hn : n ≠ 0) (hp : p ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi (n*p)))]
    (z : K) (hz : IsPrimitiveRoot z p) (j : ℕ) :
    eulerProjectiveCurve K xi (n*p) (mul_ne_zero hn hp) ⟶
      eulerProjectiveCurve K xi (n*p) (mul_ne_zero hn hp) :=
  eulerCurveHom K xi (n*p) (n*p) (mul_ne_zero hn hp) (mul_ne_zero hn hp)
    (deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz))

theorem eulerCyclicDeckCurveMap_over_old (n p : ℕ) (hn : n ≠ 0) (hp : p ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    [Fact (Irreducible (kummerPolynomial K xi (n*p)))]
    (z : K) (hz : IsPrimitiveRoot z p) (j : ℕ) :
    eulerCyclicDeckCurveMap K xi n p hn hp z hz j ≫ eulerOldCurveMap K xi n p hn hp =
      eulerOldCurveMap K xi n p hn hp := by
  have h : (deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz)).comp
      (oldPull K xi n p) = oldPull K xi n p := by
    apply AlgHom.ext
    intro y
    exact deck_oldPull K xi n p z hz j y
  unfold eulerCyclicDeckCurveMap eulerOldCurveMap
  rw [eulerCurveHom_comp, h]

/-- The rotation and its inverse on the normal projective curve. -/
def eulerRotationIso (n : ℕ) (hn : n ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    (z : K) (hz : z^n = 1) (h0 : z ≠ 0) :
    eulerProjectiveCurve K xi n hn ≅ eulerProjectiveCurve K xi n hn where
  hom := eulerCurveHom K xi n n hn hn (deckHom K xi n z hz)
  inv := eulerCurveHom K xi n n hn hn (deckHom K xi n z⁻¹ (deckRoot_inv K n z hz))
  hom_inv_id := by
    rw [eulerCurveHom_comp, deckHom_inverse_comp K xi n z z⁻¹ hz
      (deckRoot_inv K n z hz) (inv_mul_cancel₀ h0), eulerCurveHom_id]
  inv_hom_id := by
    rw [eulerCurveHom_comp, deckHom_inverse_comp K xi n z⁻¹ z
      (deckRoot_inv K n z hz) hz (mul_inv_cancel₀ h0), eulerCurveHom_id]

theorem eulerCurve_dihedral (n : ℕ) (hn : n ≠ 0) (hx : xi ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    (z : K) (hz : z^n = 1) (h0 : z ≠ 0) :
    eulerInvolutionCurveMap K xi n hn hx ≫ (eulerRotationIso K xi n hn z hz h0).hom =
    (eulerRotationIso K xi n hn z hz h0).inv ≫ eulerInvolutionCurveMap K xi n hn hx := by
  simp only [eulerRotationIso,eulerInvolutionCurveMap,eulerCurveHom_comp,
    deckHom_involution_intertwines K xi n z hz h0 hn hx]

/-- The symmetric operator commutes with the involution in every
covariant additive target, before passing to any primitive summand. -/
theorem symmetric_rotation_commutes {C : Type*} [Category C] [Preadditive C]
    (F : NormalProjectiveCurve K ⥤ C)
    (n : ℕ) (hn : n ≠ 0) (hx : xi ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    (z : K) (hz : z^n = 1) (h0 : z ≠ 0) :
    let r := eulerRotationIso K xi n hn z hz h0
    let i := eulerInvolutionCurveMap K xi n hn hx
    F.map i ≫ (F.map r.hom + F.map r.inv) =
      (F.map r.hom + F.map r.inv) ≫ F.map i := by
  intro r i
  have h : i ≫ r.hom = r.inv ≫ i := eulerCurve_dihedral K xi n hn hx z hz h0
  have h' : i ≫ r.inv = r.hom ≫ i := by
    apply (cancel_mono r.hom).mp
    simp only [Category.assoc, r.inv_hom_id, Category.comp_id, h, r.hom_inv_id_assoc]
  rw [Preadditive.comp_add,Preadditive.add_comp,← F.map_comp,← F.map_comp,h,h',
    F.map_comp,F.map_comp,add_comm]

/-- A rotation at level np induces rotation by its pth power at level n.
This square is for the full action, including rotations outside μ_p. -/
theorem eulerOldCurveMap_rotation (n p : ℕ) (hn : n ≠ 0) (hp : p ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    [Fact (Irreducible (kummerPolynomial K xi (n*p)))]
    (z : K) (hz : z^(n*p) = 1) (h0 : z ≠ 0) :
    let hw : (z^p)^n = 1 := by rw [← pow_mul, Nat.mul_comm p n, hz]
    (eulerRotationIso K xi (n*p) (mul_ne_zero hn hp) z hz h0).hom ≫
      eulerOldCurveMap K xi n p hn hp =
    eulerOldCurveMap K xi n p hn hp ≫
      (eulerRotationIso K xi n hn (z^p) hw (pow_ne_zero p h0)).hom := by
  intro hw
  have sq : (deckHom K xi (n*p) z hz).comp (oldPull K xi n p) =
      (oldPull K xi n p).comp (deckHom K xi n (z^p) hw) := by
    apply AdjoinRoot.algHom_ext'
    · apply ratFunc_algHom_ext K
      change deckHom K xi (n*p) z hz (oldPull K xi n p (xCoordinate K xi n)) =
        oldPull K xi n p (deckHom K xi n (z^p) hw (xCoordinate K xi n))
      rw [oldPull_x,deckHom_x,deckHom_x,oldPull_x]
    · change deckHom K xi (n*p) z hz (oldPull K xi n p (uCoordinate K xi n)) =
        oldPull K xi n p (deckHom K xi n (z^p) hw (uCoordinate K xi n))
      rw [oldPull_u,map_pow,deckHom_u,deckHom_u,map_mul,AlgHom.commutes,
        oldPull_u,mul_pow,map_pow]
  simp only [eulerRotationIso,eulerOldCurveMap,eulerCurveHom_comp,sq]


/-! The old-level morphism on both actual Euler coordinate subalgebras.
These restrictions are needed to compare the global curve morphism with
the chart-level ramification and quotient maps. -/
section OldCharts
variable (n p : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi n))]
  [Fact (Irreducible (kummerPolynomial K xi (n*p)))]

theorem oldPull_hyperellipticV :
    oldPull K xi n p (eulerHyperellipticV K xi n) =
      eulerHyperellipticV K xi (n*p) := by
  unfold eulerHyperellipticV
  simp only [map_sub, map_mul, map_add, map_one, map_ofNat,
    AlgHom.commutes, oldPull_x, map_pow, oldPull_u]
  rw [← pow_mul, Nat.mul_comm p n]

theorem oldPull_chartU (infinity : Bool) :
    oldPull K xi n p (eulerChartU K xi n infinity) =
      (eulerChartU K xi (n*p) infinity)^p := by
  cases infinity
  · simp only [eulerChartU, Bool.false_eq_true, if_false, oldPull_u]
  · simp only [eulerChartU, if_true, map_inv₀, oldPull_u, inv_pow]

theorem oldPull_chartV (infinity : Bool) :
    oldPull K xi n p (eulerChartV K xi n infinity) =
      eulerChartV K xi (n*p) infinity := by
  cases infinity
  · simp only [eulerChartV, Bool.false_eq_true, if_false, oldPull_hyperellipticV]
  · simp only [eulerChartV, if_true, map_div₀, oldPull_hyperellipticV,
      map_pow, oldPull_u]
    rw [← pow_mul, Nat.mul_comm p n]

theorem oldPull_chart_mem (infinity : Bool)
    (y : EulerField K xi n) (hy : y ∈ eulerChart K xi n infinity) :
    oldPull K xi n p y ∈ eulerChart K xi (n*p) infinity := by
  let A := eulerChart K xi n infinity
  let B := eulerChart K xi (n*p) infinity
  have hu : eulerChartU K xi (n*p) infinity ∈ B :=
    Algebra.subset_adjoin (by simp)
  have hv : eulerChartV K xi (n*p) infinity ∈ B :=
    Algebra.subset_adjoin (by simp)
  have hle : A ≤ B.comap (oldPull K xi n p) := by
    change Algebra.adjoin K _ ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change t ∈ ({eulerChartU K xi n infinity,
      eulerChartV K xi n infinity} : Set (EulerField K xi n)) at ht
    change oldPull K xi n p t ∈ B
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rw [oldPull_chartU K xi n p infinity]
      exact B.pow_mem hu p
    · rw [oldPull_chartV K xi n p infinity]
      exact hv
  exact hle hy

/-- Actual affine chart pullback of the old-level map, on either chart. -/
def eulerOldChartHom (infinity : Bool) :
    eulerChart K xi n infinity →ₐ[K] eulerChart K xi (n*p) infinity where
  toFun y := ⟨oldPull K xi n p y,
    oldPull_chart_mem K xi n p infinity y y.property⟩
  map_one' := Subtype.ext (map_one (oldPull K xi n p))
  map_mul' a b := Subtype.ext (map_mul (oldPull K xi n p)
    (a : EulerField K xi n) (b : EulerField K xi n))
  map_zero' := Subtype.ext (map_zero (oldPull K xi n p))
  map_add' a b := Subtype.ext (map_add (oldPull K xi n p)
    (a : EulerField K xi n) (b : EulerField K xi n))
  commutes' c := Subtype.ext ((oldPull K xi n p).commutes c)

/-- The old-level pullback respects the actual localization overlap,
including the inverse coordinate. This is needed for the glued morphism. -/
theorem oldPull_overlap_mem (infinity : Bool)
    (y : EulerField K xi n) (hy : y ∈ eulerChartOverlap K xi n infinity) :
    oldPull K xi n p y ∈ eulerChartOverlap K xi (n*p) infinity := by
  let A := eulerChartOverlap K xi n infinity
  let B := eulerChartOverlap K xi (n*p) infinity
  let u := eulerChartU K xi (n*p) infinity
  let v := eulerChartV K xi (n*p) infinity
  have hu : u ∈ B := Algebra.subset_adjoin (by simp [u])
  have hi : u⁻¹ ∈ B := Algebra.subset_adjoin (by simp [u])
  have hv : v ∈ B := Algebra.subset_adjoin (by simp [v])
  have hle : A ≤ B.comap (oldPull K xi n p) := by
    change Algebra.adjoin K (insert (eulerChartU K xi n infinity)
      (insert (eulerChartU K xi n infinity)⁻¹
        ({eulerChartV K xi n infinity} : Set (EulerField K xi n)))) ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change oldPull K xi n p t ∈ B
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · rw [oldPull_chartU K xi n p infinity]
      exact B.pow_mem hu p
    · rw [map_inv₀, oldPull_chartU K xi n p infinity, ← inv_pow]
      exact B.pow_mem hi p
    · rw [oldPull_chartV K xi n p infinity]
      exact hv
  exact hle hy

/-- The actual algebra map on each localization overlap. -/
def eulerOldOverlapHom (infinity : Bool) :
    eulerChartOverlap K xi n infinity →ₐ[K] eulerChartOverlap K xi (n*p) infinity where
  toFun y := ⟨oldPull K xi n p y,
    oldPull_overlap_mem K xi n p infinity y y.property⟩
  map_one' := Subtype.ext (map_one (oldPull K xi n p))
  map_mul' a b := Subtype.ext (map_mul (oldPull K xi n p)
    (a : EulerField K xi n) (b : EulerField K xi n))
  map_zero' := Subtype.ext (map_zero (oldPull K xi n p))
  map_add' a b := Subtype.ext (map_add (oldPull K xi n p)
    (a : EulerField K xi n) (b : EulerField K xi n))
  commutes' c := Subtype.ext ((oldPull K xi n p).commutes c)

/-- The actual chart and overlap pullbacks give a commuting square of
algebra maps, not merely a pointwise equality on the coordinate generators. -/
theorem eulerOldChartHom_overlap (infinity : Bool) :
    (eulerOldOverlapHom K xi n p infinity).comp
      (Subalgebra.inclusion (eulerChart_le_overlap K xi n infinity)) =
    (Subalgebra.inclusion (eulerChart_le_overlap K xi (n*p) infinity)).comp
      (eulerOldChartHom K xi n p infinity) := by
  apply AlgHom.ext
  intro y
  apply Subtype.ext
  rfl

/-- The two restrictions of the actual old-level pullback agree on the
common overlap under its canonical subalgebra identification. -/
theorem eulerOldOverlapHom_naturality
    (hn : n ≠ 0) (hp : p ≠ 0) :
    (Subalgebra.inclusion
      (le_of_eq (eulerChartOverlap_eq K xi
        (n*p) (mul_ne_zero hn hp)))).comp
      (eulerOldOverlapHom K xi n p false) =
    (eulerOldOverlapHom K xi n p true).comp
      (Subalgebra.inclusion
        (le_of_eq (eulerChartOverlap_eq K xi n hn))) := by
  apply AlgHom.ext
  intro y
  apply Subtype.ext
  rfl

end OldCharts

/-- Test invariance of projective maps to another Euler model by
membership of their pullbacks in the field of the Dickson coordinates. -/
theorem projective_invariant_iff_dickson [CharZero K]
    (n k : ℕ) (hn : n ≠ 0) (hx : xi ≠ 0)
    [Fact (Irreducible (kummerPolynomial K xi n))]
    [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))]
    (f : EulerField K xi n →ₐ[K] EulerField K xi (2*k+1)) :
    let N := 2*k+1
    let hN : N ≠ 0 := Nat.succ_ne_zero _
    let u := uCoordinate K xi N
    let v := eulerHyperellipticV K xi N
    let S := IntermediateField.adjoin K
      ({PaperIIExternal.DicksonQuotient.quotientZ u,
        PaperIIExternal.DicksonQuotient.quotientW u v k} : Set (EulerField K xi N))
    eulerInvolutionCurveMap K xi N hN hx ≫ eulerCurveHom K xi n N hn hN f =
      eulerCurveHom K xi n N hn hN f ↔ ∀ y, f y ∈ S := by
  intro N hN u v S
  have mem (y : EulerField K xi n) :
      inversionHom K xi N hx (f y) = f y ↔ f y ∈ S :=
    (actual_euler_fixed_field K xi k hx).2.1 (f y)
  unfold eulerInvolutionCurveMap
  rw [eulerCurveHom_comp]
  constructor
  · intro h y
    apply (mem y).mp
    unfold eulerCurveHom at h
    have he := (eulerProjectiveEquiv K).inverse.map_injective h
    have hf := congrArg (fun t : Opposite.op (eulerFieldObject K xi N hN) ⟶
        Opposite.op (eulerFieldObject K xi n hn) => t.unop.hom.hom.hom) he
    exact DFunLike.congr_fun hf y
  · intro h
    have e : (inversionHom K xi N hx).comp f = f :=
      AlgHom.ext (fun y => (mem y).mpr (h y))
    rw [e]


/-- The actual pullback along a dominant open chart is an algebra
equivalence over the structural base field. Scalar compatibility is
deduced from the equality of structural morphisms, not postulated as
an equality of algebra maps. This is the global-to-affine bridge for
the Dickson quotient. -/
def chartFunctionFieldAlgEquiv
    {k : Type u} [Field k]
    (V W : Variety k)
    (j : V.toScheme ⟶ W.toScheme)
    [IsDominant j] [IsOpenImmersion j]
    (hj : j ≫ W.structureMap = V.structureMap) :
    W.toScheme.functionField ≃ₐ[k] V.toScheme.functionField := by
  letI : IsIso (Scheme.Hom.functionFieldMap j) :=
    isIso_functionFieldMap_of_isOpenImmersion j
  have hbij : Function.Bijective (Scheme.Hom.functionFieldMap j).hom :=
    ConcreteCategory.bijective_of_isIso (Scheme.Hom.functionFieldMap j)
  exact AlgEquiv.ofRingEquiv (R := k)
    (f := RingEquiv.ofBijective _ hbij)
    (functionFieldMap_functionFieldAlgebraMap V W j hj)

/-- Retain the actual pullback, so subsequent coordinate comparisons
cannot replace the chart equivalence by an unrelated field isomorphism. -/
theorem chartFunctionFieldAlgEquiv_apply
    {k : Type u} [Field k]
    (V W : Variety k)
    (j : V.toScheme ⟶ W.toScheme)
    [IsDominant j] [IsOpenImmersion j]
    (hj : j ≫ W.structureMap = V.structureMap)
    (x : W.toScheme.functionField) :
    chartFunctionFieldAlgEquiv V W j hj x =
      (Scheme.Hom.functionFieldMap j).hom x := by
  rfl

end
end PaperIIExternal.NormalizedEuler

#print axioms PaperIIExternal.NormalizedEuler.eulerField_essFiniteType
#print axioms PaperIIExternal.NormalizedEuler.eulerField_trdeg
#print axioms PaperIIExternal.NormalizedEuler.eulerFieldObject
#print axioms PaperIIExternal.NormalizedEuler.eulerProjectiveEquiv
#print axioms PaperIIExternal.NormalizedEuler.eulerProjectiveCurve
#print axioms PaperIIExternal.NormalizedEuler.eulerProjectiveFieldIso
#print axioms PaperIIExternal.NormalizedEuler.eulerFieldHom
#print axioms PaperIIExternal.NormalizedEuler.eulerCurveHom
#print axioms PaperIIExternal.NormalizedEuler.eulerCurveHom_id
#print axioms PaperIIExternal.NormalizedEuler.eulerCurveHom_comp
#print axioms PaperIIExternal.NormalizedEuler.eulerOldCurveMap
#print axioms PaperIIExternal.NormalizedEuler.eulerInvolutionCurveMap
#print axioms PaperIIExternal.NormalizedEuler.eulerInvolutionCurveMap_square
#print axioms PaperIIExternal.NormalizedEuler.eulerOldCurveMap_involution_commutes
#print axioms PaperIIExternal.NormalizedEuler.eulerCyclicDeckCurveMap
#print axioms PaperIIExternal.NormalizedEuler.eulerCyclicDeckCurveMap_over_old
#print axioms PaperIIExternal.NormalizedEuler.eulerRotationIso
#print axioms PaperIIExternal.NormalizedEuler.eulerCurve_dihedral
#print axioms PaperIIExternal.NormalizedEuler.symmetric_rotation_commutes
#print axioms PaperIIExternal.NormalizedEuler.eulerOldCurveMap_rotation

#print axioms PaperIIExternal.NormalizedEuler.oldPull_hyperellipticV
#print axioms PaperIIExternal.NormalizedEuler.oldPull_chartU
#print axioms PaperIIExternal.NormalizedEuler.oldPull_chartV
#print axioms PaperIIExternal.NormalizedEuler.oldPull_chart_mem
#print axioms PaperIIExternal.NormalizedEuler.eulerOldChartHom

#print axioms PaperIIExternal.NormalizedEuler.oldPull_overlap_mem
#print axioms PaperIIExternal.NormalizedEuler.eulerOldOverlapHom
#print axioms PaperIIExternal.NormalizedEuler.eulerOldChartHom_overlap
#print axioms PaperIIExternal.NormalizedEuler.eulerOldOverlapHom_naturality
#print axioms PaperIIExternal.NormalizedEuler.eulerCurveHom_fieldIso_naturality
#print axioms PaperIIExternal.NormalizedEuler.projective_invariant_iff_dickson

#print axioms PaperIIExternal.NormalizedEuler.chartFunctionFieldAlgEquiv
#print axioms PaperIIExternal.NormalizedEuler.chartFunctionFieldAlgEquiv_apply
