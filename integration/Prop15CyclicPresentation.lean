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


/-! The scalar tower is the actual oldPull embedding, not a chosen
extension of the old function field. No root of unity or splitting-field
hypothesis is needed for this degree computation. -/
local notation "F" => EulerField K xi n

theorem cyclicField_scalarTower :
    letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
    IsScalarTower (RatFunc K) F E := by
  letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro c
  change AdjoinRoot.of (kummerPolynomial K xi (n*p)) c =
    oldPull K xi n p (AdjoinRoot.of (kummerPolynomial K xi n) c)
  exact (oldPull_coeff K xi n p c).symm

set_option maxHeartbeats 5000000 in
theorem cyclicField_degree (hn : n ≠ 0) (hp : p ≠ 0) :
    letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
    Module.finrank F E = p := by
  letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
  letI : IsScalarTower (RatFunc K) F E := cyclicField_scalarTower K xi n p
  have hm : (kummerPolynomial K xi n).Monic :=
    Polynomial.monic_X_pow_sub_C _ hn
  have hM : (kummerPolynomial K xi (n*p)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (mul_ne_zero hn hp)
  have hF : Module.finrank (RatFunc K) F = n := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hm).basis,
      Fintype.card_fin]
    change (kummerPolynomial K xi n).natDegree = n
    unfold kummerPolynomial
    exact Polynomial.natDegree_X_pow_sub_C (radicand K xi)
  have hE : Module.finrank (RatFunc K) E = n*p := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hM).basis,
      Fintype.card_fin]
    change (kummerPolynomial K xi (n*p)).natDegree = n*p
    unfold kummerPolynomial
    exact Polynomial.natDegree_X_pow_sub_C (radicand K xi)
  have h := Module.finrank_mul_finrank (RatFunc K) F E
  rw [hF,hE] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) h

/-- Both the finite and the infinity chart coordinates generate the
actual higher field over the embedded old field. -/
theorem cyclicField_chart_generates :
    letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
    IntermediateField.adjoin F ({eulerChartU K xi (n*p) b} : Set E) = ⊤ := by
  letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
  letI : IsScalarTower (RatFunc K) F E := cyclicField_scalarTower K xi n p
  have hu : IntermediateField.adjoin F ({uCoordinate K xi (n*p)} : Set E) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top (RatFunc K)
      (uCoordinate_generates K xi (n*p))
  cases b
  · exact hu
  · let S := IntermediateField.adjoin F
        ({eulerChartU K xi (n*p) true} : Set E)
    have hmem : eulerChartU K xi (n*p) true ∈ S :=
      IntermediateField.subset_adjoin F _ (by simp)
    have hinv : uCoordinate K xi (n*p) ∈ S := by
      have h := S.inv_mem hmem
      simpa [eulerChartU] using h
    change S = ⊤
    apply top_unique
    rw [← hu]
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    have he : y = uCoordinate K xi (n*p) := Set.mem_singleton_iff.mp hy
    simpa [he] using hinv

set_option maxHeartbeats 5000000 in
/-- The actual chart root has minimal polynomial degree p over the old
function field. This is the degree input for chart-presentation injectivity,
not an assumed linear independence or a chosen abstract field embedding. -/
theorem cyclicField_chart_minpoly_degree (hn : n ≠ 0) (hp : p ≠ 0) :
    letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
    (minpoly F (eulerChartU K xi (n*p) b)).natDegree = p := by
  letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
  have hi : IsIntegral F (eulerChartU K xi (n*p) b) := by
    refine ⟨X^p - C (eulerChartU K xi n b), Polynomial.monic_X_pow_sub_C _ hp, ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change eulerChartU K xi (n*p) b ^ p -
      oldPull K xi n p (eulerChartU K xi n b) = 0
    rw [oldPull_chartU, sub_self]
  have h := IntermediateField.adjoin.finrank hi
  rw [cyclicField_chart_generates K xi n p b, IntermediateField.finrank_top'] at h
  exact h.symm.trans (cyclicField_degree K xi n p hn hp)

end
end PaperIIExternal.NormalizedEuler

#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPolynomial
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPolynomial_monic
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPolynomial_eval
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPresentation
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPresentation_surjective

#print axioms PaperIIExternal.NormalizedEuler.cyclicField_scalarTower
#print axioms PaperIIExternal.NormalizedEuler.cyclicField_degree
#print axioms PaperIIExternal.NormalizedEuler.cyclicField_chart_generates
#print axioms PaperIIExternal.NormalizedEuler.cyclicField_chart_minpoly_degree
