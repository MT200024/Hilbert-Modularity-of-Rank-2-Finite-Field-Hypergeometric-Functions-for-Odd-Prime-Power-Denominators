import Prop15CyclicTransfer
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
  unfold eulerCurveHom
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
  unfold eulerCurveHom
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  rfl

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
