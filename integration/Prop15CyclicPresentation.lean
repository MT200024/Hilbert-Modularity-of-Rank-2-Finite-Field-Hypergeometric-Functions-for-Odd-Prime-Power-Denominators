import Prop15CyclicCharts
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-! Concrete monic presentation of the cyclic Euler chart map.
This file constructs the quotient map and develops its exact finite-free
basis using the actual cyclic function-field degree. -/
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
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hE : Module.finrank (RatFunc K) E = n*p := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hM).basis,
      Fintype.card_fin]
    change (kummerPolynomial K xi (n*p)).natDegree = n*p
    unfold kummerPolynomial
    rw [Polynomial.natDegree_X_pow_sub_C]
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

set_option maxHeartbeats 10000000 in
/-- The actual monic chart presentation is injective: the remainder of
a kernel element would give a polynomial over the old function field
of degree smaller than the already computed minimal polynomial. -/
theorem cyclicChartPresentation_injective (hn : n ≠ 0) (hp : p ≠ 0) :
    Function.Injective (cyclicChartPresentation K xi n p b) := by
  letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
  let A₀ : Subalgebra K F := A
  let B₀ : Subalgebra K E := B
  let f := cyclicChartPolynomial K xi n p b
  let g := cyclicChartPresentation K xi n p b
  let i : A →+* F := A₀.val.toRingHom
  let j : B →+* E := B₀.val.toRingHom
  have hi : Function.Injective i := Subtype.val_injective
  have hm : f.Monic := cyclicChartPolynomial_monic K xi n p b hp
  have hd : f.natDegree = p := by
    change (X^p - C (eulerChartCoordinate K xi n b)).natDegree = p
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hf : f ≠ 1 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [hd, Polynomial.natDegree_one] at hh
    exact hp hh
  have hkernel : ∀ z : AdjoinRoot f, g z = 0 → z = 0 := by
    intro z hz
    obtain ⟨s, hs⟩ := AdjoinRoot.mk_surjective z
    let r := s %ₘ f
    have hr : AdjoinRoot.mk f r = z := by
      have h := AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk f s)
      rw [AdjoinRoot.modByMonicHom_mk] at h
      exact h.trans hs
    have hzero : Polynomial.eval₂ (oldPullChartHom K xi n p b).toRingHom
        (eulerChartCoordinate K xi (n*p) b) r = 0 := by
      have h : g (AdjoinRoot.mk f r) = 0 := by rw [hr, hz]
      change (cyclicChartPresentation K xi n p b)
        (AdjoinRoot.mk (cyclicChartPolynomial K xi n p b) r) = 0 at h
      -- Evaluation of liftAlgHom on mk is definitional.
      exact h
    have heval : Polynomial.eval₂ (algebraMap F E)
        (eulerChartU K xi (n*p) b) (r.map i) = 0 := by
      rw [Polynomial.eval₂_map]
      have h := congrArg j hzero
      rw [Polynomial.hom_eval₂, map_zero] at h
      exact h
    have hdiv : minpoly F (eulerChartU K xi (n*p) b) ∣ r.map i :=
      minpoly.dvd F _ heval
    have hsmall : r.natDegree < p := by
      rw [← hd]
      exact Polynomial.natDegree_modByMonic_lt s hm hf
    have hmapzero : r.map i = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdiv hne
      rw [cyclicField_chart_minpoly_degree K xi n p b hn hp] at hle
      have hle' : (r.map i).natDegree ≤ r.natDegree :=
        Polynomial.natDegree_map_le
      exact (not_lt_of_ge (hle.trans hle')) hsmall
    have hrzero : r = 0 := (Polynomial.map_eq_zero_iff hi).mp hmapzero
    rw [hrzero, map_zero] at hr
    exact hr.symm
  intro x y hxy
  have h : g (x-y) = 0 := by
    rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hkernel _ h)

/-- The isomorphism is the verified concrete quotient homomorphism, not
an abstract isomorphism chosen from an equality of ranks. -/
def cyclicChartPresentationEquiv (hn : n ≠ 0) (hp : p ≠ 0) :
    AdjoinRoot (cyclicChartPolynomial K xi n p b) ≃ₐ[K] B :=
  AlgEquiv.ofBijective (cyclicChartPresentation K xi n p b)
    ⟨cyclicChartPresentation_injective K xi n p b hn hp,
      cyclicChartPresentation_surjective K xi n p b⟩

set_option maxHeartbeats 10000000 in
/-- Transfer the monic quotient basis using the actual old-chart algebra
structure, checking scalar compatibility on the coefficient inclusion. -/
def cyclicChartBasis (hn : n ≠ 0) (hp : p ≠ 0) :
    letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
    Module.Basis (Fin p) A B := by
  letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
  let f := cyclicChartPolynomial K xi n p b
  let e := cyclicChartPresentationEquiv K xi n p b hn hp
  have hm : f.Monic := cyclicChartPolynomial_monic K xi n p b hp
  have hd : f.natDegree = p := by
    change (X^p - C (eulerChartCoordinate K xi n b)).natDegree = p
    rw [Polynomial.natDegree_X_pow_sub_C]
  let l : AdjoinRoot f ≃ₗ[A] B :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := by
        intro a x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        have hc : e (algebraMap A (AdjoinRoot f) a) =
            algebraMap A B a := by
          change (cyclicChartPresentation K xi n p b)
            (AdjoinRoot.of f a) = oldPullChartHom K xi n p b a
          exact AdjoinRoot.liftAlgHom_of _ _ _ _ _
        rw [hc, RingHom.id_apply] }
  exact ((AdjoinRoot.powerBasis' hm).basis.map l).reindex (finCongr hd)

/-! The actual cyclic deck maps as embeddings over the old function
field, and comparison of their product with the determinant field norm.
No norm identity or normality of the extension is assumed. -/

variable (z : K) (hz : IsPrimitiveRoot z p)
include hz

def cyclicRelativeDeck (j : Fin p) :
    letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
    E →ₐ[F] E := by
  letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
  exact {
    toRingHom := (deckHom K xi (n*p) (z^(j : ℕ))
      (cyclic_power K n p z (j : ℕ) hz)).toRingHom
    commutes' := fun y => deck_oldPull K xi n p z hz (j : ℕ) y }

theorem cyclicRelativeDeck_injective (hn : n ≠ 0) (hp : p ≠ 0) :
    letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
    Function.Injective (cyclicRelativeDeck K xi n p z hz) := by
  letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
  intro i j hij
  have he := DFunLike.congr_fun hij (uCoordinate K xi (n*p))
  change deckHom K xi (n*p) (z^(i : ℕ)) (cyclic_power K n p z i hz)
      (uCoordinate K xi (n*p)) =
    deckHom K xi (n*p) (z^(j : ℕ)) (cyclic_power K n p z j hz)
      (uCoordinate K xi (n*p)) at he
  rw [deckHom_u, deckHom_u] at he
  have hpow : z^(i : ℕ) = z^(j : ℕ) :=
    (algebraMap K E).injective
      (mul_right_cancel₀ (uCoordinate_ne_zero K xi (n*p) (mul_ne_zero hn hp)) he)
  exact Fin.ext (hz.pow_inj i.isLt j.isLt hpow)

set_option maxHeartbeats 8000000 in
theorem cyclicField_norm_eq_product [CharZero K] (hn : n ≠ 0)
    (hp : p ≠ 0) (y : E) :
    letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
    oldPull K xi n p (Algebra.norm F y) = cyclicProduct K xi n p z hz y := by
  classical
  letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hd : Module.finrank F E = p := cyclicField_degree K xi n p hn hp
  letI : FiniteDimensional F E :=
    FiniteDimensional.of_finrank_pos (hd.symm ▸ Nat.pos_of_ne_zero hp)
  let C := AlgebraicClosure E
  letI : Algebra F C := ((algebraMap E C).comp (algebraMap F E)).toAlgebra
  let g : Fin p → (E →ₐ[F] C) := fun j =>
    { toRingHom := (algebraMap E C).comp (cyclicRelativeDeck K xi n p z hz j).toRingHom
      commutes' := fun x => congrArg (algebraMap E C)
        ((cyclicRelativeDeck K xi n p z hz j).commutes x) }
  have hg : Function.Injective g := by
    intro i j hij
    apply cyclicRelativeDeck_injective K xi n p z hz hn hp
    ext x
    apply (algebraMap E C).injective
    exact DFunLike.congr_fun hij x
  have hcard : Fintype.card (Fin p) = Fintype.card (E →ₐ[F] C) := by
    rw [Fintype.card_fin, AlgHom.card F E C, hd]
  let e := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hcard⟩)
  apply (algebraMap E C).injective
  calc
    algebraMap E C (oldPull K xi n p (Algebra.norm F y)) =
        ∏ t : E →ₐ[F] C, t y :=
      Algebra.norm_eq_prod_embeddings F C y
    _ = ∏ j : Fin p, g j y :=
      (Fintype.prod_equiv e (fun j => g j y) (fun t => t y) (fun _ => rfl)).symm
    _ = algebraMap E C (cyclicProduct K xi n p z hz y) := by
      rw [cyclicProduct, map_prod, ← Fin.prod_univ_eq_prod_range]
      rfl


/-! Comparison of chart and generic-fibre norms using compatible power
bases. In particular no etaleness of the original chart is required. -/
omit hz
section MatrixNormComparison
variable {R S L M I : Type*} [CommRing R] [CommRing S]
  [CommRing L] [CommRing M] [Algebra R S] [Algebra L M]
  [Fintype I] [DecidableEq I]

theorem norm_map_of_matching_bases
    (f : R →+* L) (g : S →+* M)
    (c : Module.Basis I R S) (d : Module.Basis I L M)
    (hc : ∀ a : R, g (algebraMap R S a) = algebraMap L M (f a))
    (hb : ∀ i : I, g (c i) = d i) (x : S) :
    f (Algebra.norm R x) = Algebra.norm L (g x) := by
  classical
  have repr_map (y : S) (i : I) :
      f (c.repr y i) = d.repr (g y) i := by
    have h := congrArg g (c.sum_repr y)
    simp only [map_sum, Algebra.smul_def, map_mul, hc, hb] at h
    have hs : (∑ j : I, f (c.repr y j) • d j) = g y := by
      simpa only [Algebra.smul_def] using h
    have he := congrArg (fun t : M => (d.repr t : I → L)) hs
    rw [Module.Basis.repr_sum_self] at he
    exact congrFun he i
  rw [Algebra.norm_eq_matrix_det c, Algebra.norm_eq_matrix_det d,
    f.map_det]
  congr 1
  ext i j
  change f (Algebra.leftMulMatrix c x i j) =
    Algebra.leftMulMatrix d (g x) i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    repr_map, map_mul, hb]

end MatrixNormComparison

/-! A reusable generic-fibre comparison for the cyclic cover after
base change to an integral parameter scheme. The degree, compatible
bases, and the actual deck actions are hypotheses; the norm identity
itself is a deduction, not an additional premise. -/
section GenericDeckNorm
variable {R S L M I : Type*} [CommRing R] [CommRing S]
  [Field L] [Field M] [CharZero L] [Algebra R S] [Algebra L M]
  [FiniteDimensional L M] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 8000000 in
theorem norm_eq_product_of_distinct_field_decks
    (d : I → (M →ₐ[L] M)) (hd : Function.Injective d)
    (hcard : Fintype.card I = Module.finrank L M) (y : M) :
    algebraMap L M (Algebra.norm L y) = ∏ i : I, d i y := by
  classical
  let C := AlgebraicClosure M
  letI : Algebra L C := ((algebraMap M C).comp (algebraMap L M)).toAlgebra
  let g : I → (M →ₐ[L] C) := fun j =>
    { toRingHom := (algebraMap M C).comp (d j).toRingHom
      commutes' := fun x => congrArg (algebraMap M C) ((d j).commutes x) }
  have hg : Function.Injective g := by
    intro i j hij
    apply hd
    ext x
    apply (algebraMap M C).injective
    exact DFunLike.congr_fun hij x
  have hc : Fintype.card I = Fintype.card (M →ₐ[L] C) := by
    rw [AlgHom.card L M C]
    exact hcard
  let e := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hc⟩)
  apply (algebraMap M C).injective
  calc
    algebraMap M C (algebraMap L M (Algebra.norm L y)) =
        ∏ t : M →ₐ[L] C, t y :=
      Algebra.norm_eq_prod_embeddings L C y
    _ = ∏ i : I, g i y :=
      (Fintype.prod_equiv e (fun i => g i y) (fun t => t y) (fun _ => rfl)).symm
    _ = algebraMap M C (∏ i : I, d i y) := by
      rw [map_prod]
      rfl

set_option maxHeartbeats 8000000 in
/-- Compare the determinant norm on a finite free section ring with
the actual deck product using a compatible generic field basis. -/
theorem norm_eq_product_of_matching_field_bases
    (f : R →+* L) (g : S →+* M) (hg : Function.Injective g)
    (c : Module.Basis I R S) (b : Module.Basis I L M)
    (hc : ∀ a : R, g (algebraMap R S a) = algebraMap L M (f a))
    (hb : ∀ i : I, g (c i) = b i)
    (d : I → (M →ₐ[L] M)) (hd : Function.Injective d)
    (hcard : Fintype.card I = Module.finrank L M)
    (deck : I → (S →+* S))
    (hdeck : ∀ i x, g (deck i x) = d i (g x)) (x : S) :
    algebraMap R S (Algebra.norm R x) = ∏ i : I, deck i x := by
  classical
  apply hg
  rw [map_prod]
  calc
    g (algebraMap R S (Algebra.norm R x)) =
        algebraMap L M (f (Algebra.norm R x)) := hc _
    _ = algebraMap L M (Algebra.norm L (g x)) :=
      congrArg (algebraMap L M) (norm_map_of_matching_bases f g c b hc hb x)
    _ = ∏ i : I, d i (g x) :=
      norm_eq_product_of_distinct_field_decks d hd hcard (g x)
    _ = ∏ i : I, g (deck i x) := by
      apply Finset.prod_congr rfl
      intro i _
      exact (hdeck i x).symm

end GenericDeckNorm

set_option maxHeartbeats 10000000 in
theorem cyclicChartBasis_apply (hn : n ≠ 0) (hp : p ≠ 0) (j : Fin p) :
    letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
    cyclicChartBasis K xi n p b hn hp j =
      eulerChartCoordinate K xi (n*p) b ^ (j : ℕ) := by
  letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
  unfold cyclicChartBasis
  simp only [Module.Basis.reindex_apply, Module.Basis.map_apply,
    PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  change cyclicChartPresentationEquiv K xi n p b hn hp
    (AdjoinRoot.root (cyclicChartPolynomial K xi n p b) ^ (j : ℕ)) = _
  rw [map_pow]
  congr 1
  change cyclicChartPresentation K xi n p b
    (AdjoinRoot.root (cyclicChartPolynomial K xi n p b)) = _
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

set_option maxHeartbeats 10000000 in
theorem cyclicChart_norm_field (hn : n ≠ 0) (hp : p ≠ 0) (x : B) :
    letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
    letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
    ((Algebra.norm A x : A) : F) = Algebra.norm F (x : E) := by
  classical
  letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
  letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
  have hi : IsIntegral F (eulerChartU K xi (n*p) b) := by
    refine ⟨X^p - C (eulerChartU K xi n b), Polynomial.monic_X_pow_sub_C _ hp, ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change eulerChartU K xi (n*p) b ^ p -
      oldPull K xi n p (eulerChartU K xi n b) = 0
    rw [oldPull_chartU, sub_self]
  let pb := PowerBasis.ofAdjoinSimpleEqTop hi (cyclicField_chart_generates K xi n p b)
  have hd : pb.dim = p := by
    rw [show pb.dim = (minpoly F (eulerChartU K xi (n*p) b)).natDegree from
      PowerBasis.ofAdjoinSimpleEqTop_dim _ _]
    exact cyclicField_chart_minpoly_degree K xi n p b hn hp
  let d := pb.basis.reindex (finCongr hd)
  let c := cyclicChartBasis K xi n p b hn hp
  let i : A →+* F := (eulerChart K xi n b).val.toRingHom
  let j : B →+* E := (eulerChart K xi (n*p) b).val.toRingHom
  change i (Algebra.norm A x) = Algebra.norm F (j x)
  apply norm_map_of_matching_bases i j c d
  · intro a
    rfl
  · intro t
    change j (cyclicChartBasis K xi n p b hn hp t) = d t
    rw [cyclicChartBasis_apply]
    rw [map_pow]
    change eulerChartU K xi (n*p) b ^ (t : ℕ) = _
    dsimp only [d]
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    change eulerChartU K xi (n*p) b ^ (t : ℕ) = pb.gen ^ (t : ℕ)
    rw [show pb.gen = eulerChartU K xi (n*p) b from
      PowerBasis.ofAdjoinSimpleEqTop_gen _ _]

include hz
set_option maxHeartbeats 10000000 in
theorem cyclicChart_norm_eq_product [CharZero K] (hn : n ≠ 0)
    (hp : p ≠ 0) (x : B) :
    letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
    oldPull K xi n p ((Algebra.norm A x : A) : F) =
      cyclicProduct K xi n p z hz (x : E) := by
  letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
  letI : Algebra F E := (oldPull K xi n p).toRingHom.toAlgebra
  rw [cyclicChart_norm_field K xi n p b hn hp]
  exact cyclicField_norm_eq_product K xi n p z hz hn hp (x : E)


/-! Restrict the actual field deck maps to each affine chart, and
express the determinant identity inside the chart ring itself. -/
set_option maxHeartbeats 10000000 in
theorem cyclicDeck_chart_mem (j : ℕ) (y : E) (hy : y ∈ B) :
    deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz) y ∈ B := by
  let d := deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz)
  have hu : eulerChartU K xi (n*p) b ∈ B := Algebra.subset_adjoin (by simp)
  have hv : eulerChartV K xi (n*p) b ∈ B := Algebra.subset_adjoin (by simp)
  have hle : B ≤ (eulerChart K xi (n*p) b).comap d := by
    change Algebra.adjoin K _ ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change t ∈ ({eulerChartU K xi (n*p) b, eulerChartV K xi (n*p) b} : Set E) at ht
    change d t ∈ B
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · cases b
      · change d (uCoordinate K xi (n*p)) ∈ eulerChart K xi (n*p) false
        dsimp only [d]
        rw [deckHom_u]
        exact (eulerChart K xi (n*p) false).mul_mem
          ((eulerChart K xi (n*p) false).algebraMap_mem _) hu
      · change d (uCoordinate K xi (n*p))⁻¹ ∈ eulerChart K xi (n*p) true
        dsimp only [d]
        rw [map_inv₀, deckHom_u, mul_inv_rev, ← map_inv₀]
        exact (eulerChart K xi (n*p) true).mul_mem hu
          ((eulerChart K xi (n*p) true).algebraMap_mem _)
    · rw [← oldPull_chartV K xi n p b]
      dsimp only [d]
      rw [deck_oldPull K xi n p z hz j, oldPull_chartV K xi n p b]
      exact hv
  exact hle hy

def cyclicChartDeck (j : ℕ) : B →ₐ[K] B where
  toFun y := ⟨deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz) y,
    cyclicDeck_chart_mem K xi n p b z hz j y y.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ (x : E) (y : E))
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ (x : E) (y : E))
  commutes' c := Subtype.ext ((deckHom K xi (n*p) (z^j)
    (cyclic_power K n p z j hz)).commutes c)

theorem cyclicChartDeck_oldPull (j : ℕ) (x : A) :
    cyclicChartDeck K xi n p b z hz j (oldPullChartHom K xi n p b x) =
      oldPullChartHom K xi n p b x := by
  apply Subtype.ext
  exact deck_oldPull K xi n p z hz j (x : F)

set_option maxHeartbeats 10000000 in
theorem cyclicChart_norm_eq_deck_product [CharZero K] (hn : n ≠ 0)
    (hp : p ≠ 0) (x : B) :
    letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
    oldPullChartHom K xi n p b (Algebra.norm A x) =
      ∏ j ∈ Finset.range p, cyclicChartDeck K xi n p b z hz j x := by
  letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
  apply Subtype.ext
  change oldPull K xi n p ((Algebra.norm A x : A) : F) =
    (eulerChart K xi (n*p) b).val
      (∏ j ∈ Finset.range p, cyclicChartDeck K xi n p b z hz j x)
  rw [map_prod]
  exact cyclicChart_norm_eq_product K xi n p b z hz hn hp x



/-- The restricted deck maps are algebra endomorphisms over the old
chart ring itself. This is the scalar structure required for base change. -/
def cyclicChartRelativeDeck (j : Fin p) :
    letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
    B →ₐ[A] B := by
  letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
  exact {
    toRingHom := (cyclicChartDeck K xi n p b z hz (j : ℕ)).toRingHom
    commutes' := fun a => cyclicChartDeck_oldPull K xi n p b z hz (j : ℕ) a }

set_option maxHeartbeats 10000000 in
theorem cyclicChart_relative_norm [CharZero K] (hn : n ≠ 0)
    (hp : p ≠ 0) (x : B) :
    letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
    algebraMap A B (Algebra.norm A x) =
      ∏ j : Fin p, cyclicChartRelativeDeck K xi n p b z hz j x := by
  letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
  change oldPullChartHom K xi n p b (Algebra.norm A x) =
    ∏ j : Fin p, cyclicChartDeck K xi n p b z hz (j : ℕ) x
  calc
    oldPullChartHom K xi n p b (Algebra.norm A x) =
        ∏ j ∈ Finset.range p, cyclicChartDeck K xi n p b z hz j x :=
      cyclicChart_norm_eq_deck_product K xi n p b z hz hn hp x
    _ = ∏ j : Fin p, cyclicChartDeck K xi n p b z hz (j : ℕ) x :=
      (Fin.prod_univ_eq_prod_range
        (fun j : ℕ => cyclicChartDeck K xi n p b z hz j x) p).symm

/-! Polynomial continuation of the chart norm identity.  Equality is
proved over the original domain; the coefficient specialization need
not be injective and its target need not be reduced. -/
omit hz
section UniversalDeckNorm
variable {R S T I J : Type*} [CommRing R] [Infinite R]
  [CommRing S] [IsDomain S] [CommRing T] [Fintype I]
  [Fintype J] [DecidableEq J]

set_option maxHeartbeats 8000000 in
theorem det_product_specializes_of_infinite_box
    (f : R →+* S) (hf : Function.Injective f)
    (m : I → Matrix J J S) (d : J → I → S)
    (h : ∀ a : I → R,
      (Matrix.of (fun j k => ∑ i : I, f (a i) * m i j k)).det =
        ∏ j : J, ∑ i : I, f (a i) * d j i)
    (g : S →+* T) (v : I → T) :
    (Matrix.of (fun j k => ∑ i : I, v i * g (m i j k))).det =
      ∏ j : J, ∑ i : I, v i * g (d j i) := by
  classical
  let M : Matrix J J (MvPolynomial I S) :=
    Matrix.of (fun j k => ∑ i : I, MvPolynomial.X i * MvPolynomial.C (m i j k))
  let Q : MvPolynomial I S :=
    ∏ j : J, ∑ i : I, MvPolynomial.X i * MvPolynomial.C (d j i)
  have hp : M.det = Q := by
    apply MvPolynomial.funext_set (fun _ : I => Set.range f)
      (fun _ => Set.infinite_range_of_injective hf)
    intro x hx
    have hx' : ∀ i : I, ∃ a : R, f a = x i := by
      intro i
      exact hx i (Set.mem_univ i)
    choose a ha using hx'
    have hm : (MvPolynomial.eval x).mapMatrix M =
        Matrix.of (fun j k => ∑ i : I, f (a i) * m i j k) := by
      ext j k
      change (MvPolynomial.eval x)
        (∑ i : I, MvPolynomial.X i * MvPolynomial.C (m i j k)) = _
      simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ha,
        Matrix.of_apply]
    have hq : (MvPolynomial.eval x) Q =
        ∏ j : J, ∑ i : I, f (a i) * d j i := by
      simp only [Q, map_prod, map_sum, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, ha]
    rw [(MvPolynomial.eval x).map_det, hm, hq]
    exact h a
  let e : MvPolynomial I S →+* T := MvPolynomial.eval₂Hom g v
  have hm : e.mapMatrix M =
      Matrix.of (fun j k => ∑ i : I, v i * g (m i j k)) := by
    ext j k
    change e (∑ i : I, MvPolynomial.X i * MvPolynomial.C (m i j k)) = _
    simp only [e, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, Matrix.of_apply]
  have hq : e Q = ∏ j : J, ∑ i : I, v i * g (d j i) := by
    simp only [Q, e, map_prod, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C]
  have he := congrArg e hp
  rw [e.map_det, hm, hq] at he
  exact he

end UniversalDeckNorm

/-! Scalar extension of the cyclic determinant identity on the actual
tensor product, including nonreduced base rings. -/
section TensorDeckNorm
open scoped TensorProduct
variable {R S T I : Type*} [CommRing R] [Infinite R]
  [CommRing S] [IsDomain S] [CommRing T] [Algebra R S] [Algebra R T]
  [Fintype I] [DecidableEq I]

set_option maxHeartbeats 10000000 in
theorem norm_eq_deck_product_tensor
    (hf : Function.Injective (algebraMap R S))
    (c : Module.Basis I R S) (d : I → S →ₐ[R] S)
    (h : ∀ x : S, algebraMap R S (Algebra.norm R x) = ∏ j : I, d j x)
    (x : T ⊗[R] S) :
    algebraMap T (T ⊗[R] S) (Algebra.norm T x) =
      ∏ j : I, Algebra.TensorProduct.map (AlgHom.id T T) (d j) x := by
  classical
  let f := algebraMap R S
  let g : S →ₐ[R] T ⊗[R] S := Algebra.TensorProduct.includeRight
  let t := c.baseChange T
  let D : I → (T ⊗[R] S →ₐ[T] T ⊗[R] S) :=
    fun j => Algebra.TensorProduct.map (AlgHom.id T T) (d j)
  have hsource (a : I → R) :
      (Matrix.of (fun j k => ∑ i : I, f (a i) *
        f (Algebra.leftMulMatrix c (c i) j k))).det =
        ∏ j : I, ∑ i : I, f (a i) * d j (c i) := by
    let y : S := ∑ i : I, a i • c i
    have hm : f.mapMatrix (Algebra.leftMulMatrix c y) =
        Matrix.of (fun j k => ∑ i : I, f (a i) *
          f (Algebra.leftMulMatrix c (c i) j k)) := by
      ext j k
      change f (Algebra.leftMulMatrix c y j k) = _
      simp [y, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply]
    have hd (j : I) : d j y = ∑ i : I, f (a i) * d j (c i) := by
      simp only [y, map_sum, map_smul, Algebra.smul_def]

    have hy := h y
    change f (Algebra.norm R y) = _ at hy
    rw [Algebra.norm_eq_matrix_det c, f.map_det, hm] at hy
    simpa only [hd] using hy
  have hg (a : R) :
      g (f a) = algebraMap T (T ⊗[R] S) (algebraMap R T a) := by
    change g (algebraMap R S a) = _
    rw [g.commutes]
    exact IsScalarTower.algebraMap_apply R T (T ⊗[R] S) a
  have hmatrix (i j k : I) :
      Algebra.leftMulMatrix t (t i) j k =
        algebraMap R T (Algebra.leftMulMatrix c (c i) j k) := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
    simp [t, Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul,
      Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
  have hdeck (i j : I) : D j (t i) = g (d j (c i)) := by
    simp [D, t, g, Module.Basis.baseChange_apply]
  let a : I → T := fun i => t.repr x i
  have hx : (∑ i : I, a i • t i) = x := t.sum_repr x
  have hm : (algebraMap T (T ⊗[R] S)).mapMatrix
      (Algebra.leftMulMatrix t x) =
      Matrix.of (fun j k => ∑ i : I, algebraMap T (T ⊗[R] S) (a i) *
        g (f (Algebra.leftMulMatrix c (c i) j k))) := by
    ext j k
    change algebraMap T (T ⊗[R] S) (Algebra.leftMulMatrix t x j k) = _
    rw [← hx]
    simp [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, hmatrix, hg]
  have hd (j : I) : D j x =
      ∑ i : I, algebraMap T (T ⊗[R] S) (a i) * g (d j (c i)) := by
    rw [← hx]
    simp only [map_sum, map_smul, Algebra.smul_def, hdeck]
  have hh := det_product_specializes_of_infinite_box f hf
    (fun i => f.mapMatrix (Algebra.leftMulMatrix c (c i)))
    (fun j i => d j (c i)) hsource g.toRingHom
    (fun i => algebraMap T (T ⊗[R] S) (a i))
  change algebraMap T (T ⊗[R] S) (Algebra.norm T x) = ∏ j : I, D j x
  rw [Algebra.norm_eq_matrix_det t, (algebraMap T (T ⊗[R] S)).map_det, hm]
  simpa only [hd] using hh

end TensorDeckNorm

include hz
open scoped TensorProduct in
set_option maxHeartbeats 10000000 in
theorem cyclicChart_tensor_norm [CharZero K] (hn : n ≠ 0) (hp : p ≠ 0)
    (R : Type*) [CommRing R] [Algebra A R] :
    letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
    ∀ x : R ⊗[A] B,
      algebraMap R (R ⊗[A] B) (Algebra.norm R x) =
        ∏ j : Fin p, Algebra.TensorProduct.map (AlgHom.id R R)
          (cyclicChartRelativeDeck K xi n p b z hz j) x := by
  letI : Algebra A B := (oldPullChartHom K xi n p b).toRingHom.toAlgebra
  letI : Infinite A := Infinite.of_injective (algebraMap K A) (algebraMap K A).injective
  have hi : Function.Injective (algebraMap A B) := by
    intro x y h
    apply Subtype.ext
    exact (oldPull K xi n p).injective (congrArg Subtype.val h)
  intro x
  exact norm_eq_deck_product_tensor hi
    (cyclicChartBasis K xi n p b hn hp)
    (cyclicChartRelativeDeck K xi n p b z hz)
    (cyclicChart_relative_norm K xi n p b z hz hn hp) x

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

#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPresentation_injective
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartPresentationEquiv
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartBasis

#print axioms PaperIIExternal.NormalizedEuler.cyclicRelativeDeck
#print axioms PaperIIExternal.NormalizedEuler.cyclicRelativeDeck_injective
#print axioms PaperIIExternal.NormalizedEuler.cyclicField_norm_eq_product

#print axioms PaperIIExternal.NormalizedEuler.norm_map_of_matching_bases
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartBasis_apply
#print axioms PaperIIExternal.NormalizedEuler.cyclicChart_norm_field
#print axioms PaperIIExternal.NormalizedEuler.cyclicChart_norm_eq_product

#print axioms PaperIIExternal.NormalizedEuler.cyclicDeck_chart_mem
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartDeck
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartDeck_oldPull
#print axioms PaperIIExternal.NormalizedEuler.cyclicChart_norm_eq_deck_product

#print axioms PaperIIExternal.NormalizedEuler.norm_eq_product_of_distinct_field_decks
#print axioms PaperIIExternal.NormalizedEuler.norm_eq_product_of_matching_field_bases
#print axioms PaperIIExternal.NormalizedEuler.cyclicChartRelativeDeck
#print axioms PaperIIExternal.NormalizedEuler.cyclicChart_relative_norm
#print axioms PaperIIExternal.NormalizedEuler.det_product_specializes_of_infinite_box
#print axioms PaperIIExternal.NormalizedEuler.norm_eq_deck_product_tensor
#print axioms PaperIIExternal.NormalizedEuler.cyclicChart_tensor_norm
