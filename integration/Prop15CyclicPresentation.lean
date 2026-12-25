import Prop15CyclicCharts

/-! Concrete monic presentation of the cyclic Euler chart map.
This file constructs the quotient map and proves surjectivity; injectivity
and the resulting exact finite-free basis are a separate obligation. -/
namespace PaperIIExternal.NormalizedEuler
open Polynomial
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (n p : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi n))]
  [Fact (Irreducible (kummerPolynomial K xi (n*p)))]
variable (b : Bool)
local notation "A" => eulerChart K xi n b
local notation "B" => eulerChart K xi (n*p) b
local notation "E" => EulerField K xi (n*p)

def cyclicChartPolynomial : Polynomial A :=
  X^p - C (eulerChartCoordinate K xi n b)

theorem cyclicChartPolynomial_monic (hp : p ≠ 0) :
    (cyclicChartPolynomial K xi n p b).Monic := by
  unfold cyclicChartPolynomial
  exact Polynomial.monic_X_pow_sub_C _ hp

theorem cyclicChartPolynomial_eval :
    Polynomial.eval₂ (oldPullChartHom K xi n p b).toRingHom
      (eulerChartCoordinate K xi (n*p) b)
      (cyclicChartPolynomial K xi n p b) = 0 := by
  rw [cyclicChartPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  apply Subtype.ext
  change eulerChartU K xi (n*p) b ^ p -
    oldPull K xi n p (eulerChartU K xi n b) = (0 : E)
  rw [oldPull_chartU, sub_self]

def cyclicChartPresentation :
    AdjoinRoot (cyclicChartPolynomial K xi n p b) →ₐ[K] B :=
  AdjoinRoot.liftAlgHom (cyclicChartPolynomial K xi n p b)
    (oldPullChartHom K xi n p b)
    (eulerChartCoordinate K xi (n*p) b)
    (cyclicChartPolynomial_eval K xi n p b)

/-- Both chart generators lie in the image of the concrete monic
quotient: U is the root, and V is the pullback of the old V.
No free-basis or field-degree premise is used for surjectivity. -/
theorem cyclicChartPresentation_surjective :
    Function.Surjective (cyclicChartPresentation K xi n p b) := by
  let f := cyclicChartPolynomial K xi n p b
  let g := cyclicChartPresentation K xi n p b
  let B₀ : Subalgebra K E := B
  let S : Subalgebra K E := (B₀.val.comp g).range
  have hU : eulerChartU K xi (n*p) b ∈ S := by
    change ∃ a : AdjoinRoot f, ((g a : B) : E) = _
    refine ⟨AdjoinRoot.root f, ?_⟩
    have h : g (AdjoinRoot.root f) =
        eulerChartCoordinate K xi (n*p) b :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    exact congrArg (fun a : B => (a : E)) h
  have hV : eulerChartV K xi (n*p) b ∈ S := by
    let v : A := ⟨eulerChartV K xi n b, Algebra.subset_adjoin (by simp)⟩
    change ∃ a : AdjoinRoot f, ((g a : B) : E) = _
    refine ⟨AdjoinRoot.of f v, ?_⟩
    have h : g (AdjoinRoot.of f v) = oldPullChartHom K xi n p b v := by
      exact AdjoinRoot.liftAlgHom_of _ _ _ _ _
    rw [h]
    change oldPull K xi n p (eulerChartV K xi n b) = _
    exact oldPull_chartV K xi n p b
  have hle : B ≤ S := by
    change Algebra.adjoin K _ ≤ S
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change t ∈ ({eulerChartU K xi (n*p) b, eulerChartV K xi (n*p) b} : Set E) at ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hU
    · exact hV
  intro y
  have hy : (y : E) ∈ S := hle y.property
  change ∃ a : AdjoinRoot f, ((g a : B) : E) = (y : E) at hy
  obtain ⟨a, ha⟩ := hy
  exact ⟨a, Subtype.ext ha⟩

end
end PaperIIExternal.NormalizedEuler

#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPolynomial
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPolynomial_monic
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPolynomial_eval
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPresentation
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPresentation_surjective
