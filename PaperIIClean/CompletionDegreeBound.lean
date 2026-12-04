import PaperIIClean.RealCyclotomicPrimes
import PaperIIClean.PadicBaseCompletion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.AlgebraicClosure

/-! The upper bound on the degree of the actual adic completion follows
from the dense, surjective tensor-product map used in Mathlib's
finite-place finiteness proof. No equality of local and global degrees
is assumed. -/
namespace PaperIIClean.Module46
open NumberField IsDedekindDomain WithZero
open scoped TensorProduct Valued
noncomputable section

section General
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
variable [w.asIdeal.LiesOver v.asIdeal]
local notation "Kv" => (v.adicCompletion K)
local notation "Lw" => (w.adicCompletion L)

local instance : Algebra Kv Lw := Module33.completionAlgebra v w
local instance : IsScalarTower K Kv Lw := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change algebraMap K Lw x = Module33.completionMap v w (algebraMap K Kv x)
  rw [Module33.completionMap_algebraMap, IsScalarTower.algebraMap_apply K L Lw]

local instance : ContinuousSMul Kv Lw where
  continuous_smul := by
    change Continuous (fun x : Kv × Lw => Module33.completionMap v w x.1 * x.2)
    exact ((Module33.continuous_completionMap v w).comp continuous_fst).mul continuous_snd

/-- Completing a number field at a specified place does not increase
its degree over the completion of the base field. -/
theorem completion_finrank_le_global :
    Module.finrank Kv Lw ≤ Module.finrank K L := by
  let Φ : Kv ⊗[K] L →ₗ[Kv] Lw :=
    (Algebra.TensorProduct.lift (Algebra.algHom Kv Kv Lw)
      (Algebra.algHom K L Lw) (fun _ _ ↦ mul_comm ..)).toLinearMap
  have h_dense : DenseRange Φ := by
    apply (w.denseRange_algebraMap L).mono
    rintro _ ⟨l, rfl⟩
    exact ⟨1 ⊗ₜ l, by simp [Φ, Algebra.algHom]⟩
  have hsurj : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.closed_of_finiteDimensional.closure_eq]
    exact h_dense.closure_range
  have hd := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_baseChange] at hd
  exact hd

/-- A local automorphism fixing all globally embedded elements is the
identity. The dense tensor-product map is surjective, so no assumption
about the continuity of this automorphism is needed. -/
theorem completion_aut_eq_one_of_global_fixed
    (sigma : Lw ≃ₐ[Kv] Lw)
    (hfix : ∀ y : L, sigma (algebraMap L Lw y) = algebraMap L Lw y) :
    sigma = 1 := by
  let Φ : Kv ⊗[K] L →ₗ[Kv] Lw :=
    (Algebra.TensorProduct.lift (Algebra.algHom Kv Kv Lw)
      (Algebra.algHom K L Lw) (fun _ _ ↦ mul_comm ..)).toLinearMap
  have h_dense : DenseRange Φ := by
    apply (w.denseRange_algebraMap L).mono
    rintro _ ⟨l, rfl⟩
    exact ⟨1 ⊗ₜ l, by simp [Φ, Algebra.algHom]⟩
  have hsurj : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.closed_of_finiteDimensional.closure_eq]
    exact h_dense.closure_range
  have hall (t : Kv ⊗[K] L) : sigma (Φ t) = Φ t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change sigma (algebraMap Kv Lw a * algebraMap L Lw b) =
        algebraMap Kv Lw a * algebraMap L Lw b
      rw [map_mul, sigma.commutes, hfix]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  apply AlgEquiv.ext
  intro y
  change sigma y = y
  obtain ⟨t,rfl⟩ := hsurj y
  exact hall t

section ValuationContinuity
open WithZeroTopology

/-- Extend the ramification power identity from global elements to all
elements of the completed base, using density and continuity. -/
theorem completion_value_all (x : Kv) :
    (Valued.v : Valuation Lw ℤᵐ⁰) (Module33.completionMap v w x) =
      ((Valued.v : Valuation Kv ℤᵐ⁰) x) ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  have hv := Valued.continuous_valuation_of_surjective
    (HeightOneSpectrum.valuedAdicCompletion_surjective K v)
  have hw := Valued.continuous_valuation_of_surjective
    (HeightOneSpectrum.valuedAdicCompletion_surjective L w)
  refine (v.denseRange_algebraMap K).induction_on
    (p := fun y : Kv =>
      (Valued.v : Valuation Lw ℤᵐ⁰) (Module33.completionMap v w y) =
        ((Valued.v : Valuation Kv ℤᵐ⁰) y) ^ v.asIdeal.ramificationIdx' w.asIdeal)
    x ?_ ?_
  · exact isClosed_eq (hw.comp (Module33.continuous_completionMap v w)) (hv.pow _)
  · exact Module33.completion_value_global v w

end ValuationContinuity


/-- Normalizing by a base element of nonzero logarithmic valuation
cancels the ramification factor on the entire completed field.
This uses the actual completion map, not a separately chosen valuation. -/
theorem normalized_order_completion (x y : Kv)
    (hy : WithZero.log ((Valued.v : Valuation Kv ℤᵐ⁰) y) ≠ 0) :
    Module23.normalizedOrder
      ((Valued.v : Valuation Lw ℤᵐ⁰) (Module33.completionMap v w y))
      ((Valued.v : Valuation Lw ℤᵐ⁰) (Module33.completionMap v w x)) =
    Module23.normalizedOrder
      ((Valued.v : Valuation Kv ℤᵐ⁰) y)
      ((Valued.v : Valuation Kv ℤᵐ⁰) x) := by
  rw [completion_value_all, completion_value_all]
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have he' : (v.asIdeal.ramificationIdx' w.asIdeal : ℚ) ≠ 0 := by
    exact_mod_cast he
  have hy' : ((WithZero.log ((Valued.v : Valuation Kv ℤᵐ⁰) y) : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast hy
  unfold Module23.normalizedOrder
  simp only [WithZero.log_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  field_simp [he', hy']


/-- The ramification index is a lower bound on the dimension of the
actual completion. Powers of a uniformizer have distinct value classes
modulo the ramification index, so a nonzero relation has a unique term
of largest multiplicative valuation. -/
theorem completion_ramification_le_finrank :
    v.asIdeal.ramificationIdx' w.asIdeal ≤ Module.finrank Kv Lw := by
  classical
  let e := v.asIdeal.ramificationIdx' w.asIdeal
  let V : Valuation Lw ℤᵐ⁰ := Valued.v
  let U : Valuation Kv ℤᵐ⁰ := Valued.v
  obtain ⟨t, ht⟩ := w.valuation_exists_uniformizer L
  let π : Lw := algebraMap L Lw t
  have hπ : V π = WithZero.exp (-1 : ℤ) := by
    change (Valued.v : Valuation Lw ℤᵐ⁰) (t : Lw) = _
    rw [HeightOneSpectrum.adicCompletion.valued_coe, ht]
  have hπ0 : V π ≠ 0 := by rw [hπ]; exact WithZero.coe_ne_zero
  have hπne : π ≠ 0 := V.ne_zero_iff.mp hπ0
  have he : e ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  let b : Fin e → Lw := fun i => π ^ i.val
  have hli : LinearIndependent Kv b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hi
    let f : Fin e → Lw := fun j => g j • b j
    have hsum : ∑ j, f j = 0 := hg
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun k => V (f k)) ⟨i, Finset.mem_univ i⟩
    have hterm (k : Fin e) (hk : g k ≠ 0) :
        WithZero.log (V (f k)) = (e : ℤ) * WithZero.log (U (g k)) - (k.val : ℤ) := by
      have hu : U (g k) ≠ 0 := U.ne_zero_iff.mpr hk
      have hmap : V (algebraMap Kv Lw (g k)) = U (g k) ^ e :=
        completion_value_all v w (g k)
      change WithZero.log (V (algebraMap Kv Lw (g k) * π ^ k.val)) = _
      have hpow : V (π ^ k.val) = V π ^ k.val := map_pow V _ _
      rw [map_mul, hmap, hpow, WithZero.log_mul (pow_ne_zero _ hu) (pow_ne_zero _ hπ0),
        hπ, WithZero.log_pow, WithZero.log_pow, WithZero.log_exp]
      simp only [nsmul_eq_mul]
      ring
    have hfne (k : Fin e) (hk : g k ≠ 0) : V (f k) ≠ 0 := by
      apply V.ne_zero_iff.mpr
      change algebraMap Kv Lw (g k) * π ^ k.val ≠ 0
      have hmapne : algebraMap Kv Lw (g k) ≠ 0 := by
        intro h
        apply hk
        apply (algebraMap Kv Lw).injective
        simpa only [map_zero] using h
      exact mul_ne_zero hmapne (pow_ne_zero _ hπne)
    have hjpos : 0 < V (f j) :=
      (pos_iff_ne_zero.mpr (hfne i hi)).trans_le (hmax i (Finset.mem_univ i))
    have hjg : g j ≠ 0 := by
      intro hz
      simpa [f, hz] using hjpos
    have hstrict : ∀ k ∈ (Finset.univ : Finset (Fin e)) \ {j},
        V (f k) < V (f j) := by
      intro k hk
      have hkj : k ≠ j := by simpa using (Finset.mem_sdiff.mp hk).2
      apply lt_of_le_of_ne (hmax k (Finset.mem_univ k))
      intro hval
      have hkg : g k ≠ 0 := by
        intro hz
        have hz' : V (f k) = 0 := by simp [f, hz]
        exact (ne_of_gt hjpos) (hval.symm.trans hz')
      have hlog := congrArg (WithZero.log : ℤᵐ⁰ → ℤ) hval
      rw [hterm k hkg, hterm j hjg] at hlog
      let A : ℤ := WithZero.log (U (g k))
      let B : ℤ := WithZero.log (U (g j))
      change (e : ℤ) * A - (k.val : ℤ) =
        (e : ℤ) * B - (j.val : ℤ) at hlog
      have hklt : (k.val : ℤ) < (e : ℤ) := by exact_mod_cast k.isLt
      have hjlt : (j.val : ℤ) < (e : ℤ) := by exact_mod_cast j.isLt
      have hk0 : 0 ≤ (k.val : ℤ) := by positivity
      have hj0 : 0 ≤ (j.val : ℤ) := by positivity
      have he0 : 0 ≤ (e : ℤ) := by positivity
      have hab : A = B := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hh : 0 ≤ B - A - 1 := by omega
          nlinarith [mul_nonneg he0 hh]
        · have hh : 0 ≤ A - B - 1 := by omega
          nlinarith [mul_nonneg he0 hh]
      rw [hab] at hlog
      apply hkj
      apply Fin.ext
      omega
    have h := V.map_sum_eq_of_lt hj hstrict
    rw [hsum, map_zero] at h
    exact (ne_of_gt hjpos) h.symm
  letI := Module33.completion_finite v w
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

end General

section Real
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [hC : IsCyclotomicExtension {p^(a+1)} ℚ F]
local instance : NeZero (p^(a+1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩

/-- The actual real-cyclotomic completion over the restricted rational
completion has dimension at most half the totient. Module38 identifies
that rational completion with Q_p. The reverse inequality is separate. -/
theorem real_completion_upper_bound (w : HeightOneSpectrum (𝓞 (Module44.realCyclotomicField (p^(a+1)) F)))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hN : 2 < p^(a+1)) :
    letI := Module33.completionAlgebra (K := ℚ) (L := (Module44.realCyclotomicField (p^(a+1)) F)) (Module33.restrictedPrime (K := ℚ) w) w
    Module.finrank ((Module33.restrictedPrime (K := ℚ) w).adicCompletion ℚ) (w.adicCompletion (Module44.realCyclotomicField (p^(a+1)) F)) ≤
      (p^(a+1)).totient / 2 := by
  letI := Module33.completionAlgebra (K := ℚ) (L := (Module44.realCyclotomicField (p^(a+1)) F)) (Module33.restrictedPrime (K := ℚ) w) w
  rw [← Module44.real_global_degree (p^(a+1)) F hN]
  exact completion_finrank_le_global (K := ℚ) (L := (Module44.realCyclotomicField (p^(a+1)) F)) (Module33.restrictedPrime (K := ℚ) w) w

/-- Compare the relative ramification index with the absolute
ramification index over the rational prime. The intervening integer
ring of Q has rank one over Z, hence its ramification index is one. -/
theorem real_relative_ramification (w : HeightOneSpectrum (𝓞 (Module44.realCyclotomicField (p^(a+1)) F)))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hN : 2 < p^(a+1)) :
    (Module33.restrictedPrime (K := ℚ) w).asIdeal.ramificationIdx' w.asIdeal = (p^(a+1)).totient / 2 := by
  classical
  let P : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hp : Prime (p : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : Nat.Prime p))
  letI : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  letI : (Module33.restrictedPrime (K := ℚ) w).asIdeal.IsPrime := (Module33.restrictedPrime (K := ℚ) w).isPrime
  letI : w.asIdeal.IsPrime := w.isPrime
  letI : (Module33.restrictedPrime (K := ℚ) w).asIdeal.LiesOver P := Module33.restrictedPrime_above (K := ℚ) (L := (Module44.realCyclotomicField (p^(a+1)) F)) p w
  letI : Fintype (Ideal.primesOver P (𝓞 ℚ)) := Fintype.ofFinite _
  let q : Ideal.primesOver P (𝓞 ℚ) :=
    ⟨(Module33.restrictedPrime (K := ℚ) w).asIdeal, ⟨inferInstance, inferInstance⟩⟩
  have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 ℚ)
  have hle : q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ ≤
      ∑ x : Ideal.primesOver P (𝓞 ℚ),
        x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ :=
    Finset.single_le_sum
      (f := fun x : Ideal.primesOver P (𝓞 ℚ) =>
        x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  rw [hsum, NumberField.RingOfIntegers.rank] at hle
  have hle' : (Module33.restrictedPrime (K := ℚ) w).asIdeal.ramificationIdx ℤ * (Module33.restrictedPrime (K := ℚ) w).asIdeal.inertiaDeg ℤ ≤ 1 := by
    simpa [q] using hle
  have hf : 0 < (Module33.restrictedPrime (K := ℚ) w).asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ _
  have he : 0 < (Module33.restrictedPrime (K := ℚ) w).asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ _
  have hmul := Nat.mul_le_mul_left ((Module33.restrictedPrime (K := ℚ) w).asIdeal.ramificationIdx ℤ) (Nat.one_le_of_lt hf)
  rw [mul_one] at hmul
  have hone : (Module33.restrictedPrime (K := ℚ) w).asIdeal.ramificationIdx ℤ = 1 := by omega
  have ht := Ideal.ramificationIdx_tower (R := ℤ) (Module33.restrictedPrime (K := ℚ) w).asIdeal w.asIdeal
  rw [hone, one_mul] at ht
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (Module33.restrictedPrime (K := ℚ) w).asIdeal w.asIdeal (Module33.restrictedPrime (K := ℚ) w).ne_bot, ← ht]
  exact Module45.real_ramification_exact p a F w.asIdeal hN

/-- Reverse inequality on the degree of the actual real cyclotomic
completion, with the identical base algebra as the upper bound. -/
theorem real_completion_lower_bound (w : HeightOneSpectrum (𝓞 (Module44.realCyclotomicField (p^(a+1)) F)))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hN : 2 < p^(a+1)) :
    letI := Module33.completionAlgebra (K := ℚ) (L := (Module44.realCyclotomicField (p^(a+1)) F)) (Module33.restrictedPrime (K := ℚ) w) w
    (p^(a+1)).totient / 2 ≤
      Module.finrank ((Module33.restrictedPrime (K := ℚ) w).adicCompletion ℚ) (w.adicCompletion (Module44.realCyclotomicField (p^(a+1)) F)) := by
  letI := Module33.completionAlgebra (K := ℚ) (L := (Module44.realCyclotomicField (p^(a+1)) F)) (Module33.restrictedPrime (K := ℚ) w) w
  rw [← real_relative_ramification p a F w hN]
  exact completion_ramification_le_finrank (K := ℚ) (L := (Module44.realCyclotomicField (p^(a+1)) F)) (Module33.restrictedPrime (K := ℚ) w) w

/-- Exact degree over the restricted rational completion (canonically
identified with Q_p by Module38). -/
theorem real_completion_degree (w : HeightOneSpectrum (𝓞 (Module44.realCyclotomicField (p^(a+1)) F)))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hN : 2 < p^(a+1)) :
    letI := Module33.completionAlgebra (K := ℚ) (L := (Module44.realCyclotomicField (p^(a+1)) F)) (Module33.restrictedPrime (K := ℚ) w) w
    Module.finrank ((Module33.restrictedPrime (K := ℚ) w).adicCompletion ℚ) (w.adicCompletion (Module44.realCyclotomicField (p^(a+1)) F)) =
      (p^(a+1)).totient / 2 := by
  letI := Module33.completionAlgebra (K := ℚ) (L := (Module44.realCyclotomicField (p^(a+1)) F)) (Module33.restrictedPrime (K := ℚ) w) w
  exact le_antisymm (real_completion_upper_bound p a F w hN)
    (real_completion_lower_bound p a F w hN)

end Real

section PadicDegree
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

variable {L : Type*} [Field L] [NumberField L]
variable (w : HeightOneSpectrum (𝓞 L)) (p : Nat.Primes)
variable [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]

local notation "vr" => (Module33.restrictedPrime (K := ℚ) w)
local notation "Qr" => (HeightOneSpectrum.adicCompletion ℚ (Module33.restrictedPrime (K := ℚ) w))
local notation "Lw" => (w.adicCompletion L)
local instance : (vr).asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ)) :=
  Module33.restrictedPrime_above p.1 w

/-- Transport the actual local degree to the ordinary p-adic field,
using the specific embedding constructed in Module38. -/
theorem padic_finrank_eq_completion :
    letI := (Module38.padicEmbedding w p).toAlgebra
    letI := Module33.completionAlgebra vr w
    Module.finrank ℚ_[p.1] Lw = Module.finrank Qr Lw := by
  let e := Module38.rationalCompletionEquiv vr p
  letI : Algebra ℚ_[p.1] Qr := e.toAlgEquiv.toRingHom.toAlgebra
  letI : Algebra Qr Lw := Module33.completionAlgebra vr w
  letI : Algebra ℚ_[p.1] Lw := (Module38.padicEmbedding w p).toAlgebra
  letI : IsScalarTower ℚ_[p.1] Qr Lw := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  have h₁ : Module.finrank ℚ_[p.1] Qr = 1 :=
    Module.finrank_of_bijective_algebraMap (R := ℚ_[p.1]) (S := Qr)
      (show Function.Bijective (algebraMap ℚ_[p.1] Qr) from e.bijective)
  have h := Module.finrank_mul_finrank ℚ_[p.1] Qr Lw
  rw [h₁, one_mul] at h
  exact h.symm

end PadicDegree

section RealPadicDegree
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
variable (p : Nat.Primes) (a : ℕ)
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p.1^(a+1)} ℚ F]
local instance : NeZero (p.1^(a+1)) := ⟨pow_ne_zero _ p.2.ne_zero⟩

/-- Exact degree over the standard p-adic field, with the actual
Module38 embedding and no assumed equality of local and global degrees. -/
theorem real_padic_completion_degree
    (w : HeightOneSpectrum (𝓞 (Module44.realCyclotomicField (p.1^(a+1)) F)))
    [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
    (hN : 2 < p.1^(a+1)) :
    letI := (Module38.padicEmbedding w p).toAlgebra
    Module.finrank ℚ_[p.1]
      (w.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) =
        (p.1^(a+1)).totient / 2 := by
  letI := (Module38.padicEmbedding w p).toAlgebra
  letI := Module33.completionAlgebra (Module33.restrictedPrime (K := ℚ) w) w
  exact (padic_finrank_eq_completion w p).trans
    (real_completion_degree p.1 a F w hN)

end RealPadicDegree

section FullCyclotomicDegree
variable {L : Type*} [Field L] [NumberField L]

/-- For any number-field place above p, the relative ramification over
the restricted rational place is its absolute ramification over Z. -/
theorem relative_ramification_over_rat (p : ℕ) [Fact (Nat.Prime p)]
    (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))] :
    (Module33.restrictedPrime (K := ℚ) w).asIdeal.ramificationIdx' w.asIdeal =
      w.asIdeal.ramificationIdx ℤ := by
  classical
  let P : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hp : Prime (p : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : Nat.Prime p))
  letI : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  letI : (Module33.restrictedPrime (K := ℚ) w).asIdeal.IsPrime := (Module33.restrictedPrime (K := ℚ) w).isPrime
  letI : w.asIdeal.IsPrime := w.isPrime
  letI : (Module33.restrictedPrime (K := ℚ) w).asIdeal.LiesOver P := Module33.restrictedPrime_above (K := ℚ) (L := L) p w
  letI : Fintype (Ideal.primesOver P (𝓞 ℚ)) := Fintype.ofFinite _
  let q : Ideal.primesOver P (𝓞 ℚ) :=
    ⟨(Module33.restrictedPrime (K := ℚ) w).asIdeal, ⟨inferInstance, inferInstance⟩⟩
  have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 ℚ)
  have hle : q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ ≤
      ∑ x : Ideal.primesOver P (𝓞 ℚ),
        x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ :=
    Finset.single_le_sum
      (f := fun x : Ideal.primesOver P (𝓞 ℚ) =>
        x.1.ramificationIdx ℤ * x.1.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  rw [hsum, NumberField.RingOfIntegers.rank] at hle
  have hle' : (Module33.restrictedPrime (K := ℚ) w).asIdeal.ramificationIdx ℤ * (Module33.restrictedPrime (K := ℚ) w).asIdeal.inertiaDeg ℤ ≤ 1 := by
    simpa [q] using hle
  have hf : 0 < (Module33.restrictedPrime (K := ℚ) w).asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ _
  have he : 0 < (Module33.restrictedPrime (K := ℚ) w).asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ _
  have hmul := Nat.mul_le_mul_left ((Module33.restrictedPrime (K := ℚ) w).asIdeal.ramificationIdx ℤ) (Nat.one_le_of_lt hf)
  rw [mul_one] at hmul
  have hone : (Module33.restrictedPrime (K := ℚ) w).asIdeal.ramificationIdx ℤ = 1 := by omega
  have ht := Ideal.ramificationIdx_tower (R := ℤ) (Module33.restrictedPrime (K := ℚ) w).asIdeal w.asIdeal
  rw [hone, one_mul] at ht
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (Module33.restrictedPrime (K := ℚ) w).asIdeal w.asIdeal (Module33.restrictedPrime (K := ℚ) w).ne_bot, ← ht]
  -- The preceding rewrite closes the equality.

end FullCyclotomicDegree

section FullPadicDegree
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
variable (p : Nat.Primes) (a : ℕ)
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p.1^(a+1)} ℚ F]
local instance : NeZero (p.1^(a+1)) := ⟨pow_ne_zero _ p.2.ne_zero⟩

/-- The full cyclotomic field has local degree equal to its totient.
This is the second degree needed in the manuscript's ratio-field lemma. -/
theorem full_padic_completion_degree
    (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))] :
    letI := (Module38.padicEmbedding w p).toAlgebra
    Module.finrank ℚ_[p.1] (w.adicCompletion F) = (p.1^(a+1)).totient := by
  letI := (Module38.padicEmbedding w p).toAlgebra
  letI := Module33.completionAlgebra (Module33.restrictedPrime (K := ℚ) w) w
  let v := Module33.restrictedPrime (K := ℚ) w
  letI : w.asIdeal.IsPrime := w.isPrime
  have hr : v.asIdeal.ramificationIdx' w.asIdeal = (p.1^(a+1)).totient := by
    rw [relative_ramification_over_rat p.1 w]
    exact Module40.cyclotomic_ramification_totient p.1 a F w.asIdeal
  have hu := completion_finrank_le_global v w
  have hl := completion_ramification_le_finrank v w
  rw [IsCyclotomicExtension.Rat.finrank (p.1^(a+1)) F] at hu
  rw [hr] at hl
  exact (padic_finrank_eq_completion w p).trans (le_antisymm hu hl)

/-- The full local completion is generated over Q_p by the embedded
global primitive root. This uses density of the global number field
and closedness of finite-dimensional subspaces, not a degree premise
for the root-generated field. -/
theorem full_padic_completion_generated_by_root
    (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))] :
    letI := (Module38.padicEmbedding w p).toAlgebra
    IntermediateField.adjoin ℚ_[p.1]
      ({algebraMap F (w.adicCompletion F)
        (IsCyclotomicExtension.zeta (p.1^(a+1)) ℚ F)} :
        Set (w.adicCompletion F)) = ⊤ := by
  classical
  let v := Module33.restrictedPrime (K := ℚ) w
  letI : v.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ)) :=
    Module33.restrictedPrime_above p.1 w
  let C := w.adicCompletion F
  let Qr := v.adicCompletion ℚ
  letI : Algebra Qr C := Module33.completionAlgebra v w
  letI : Algebra ℚ_[p.1] C := (Module38.padicEmbedding w p).toAlgebra
  letI : IsScalarTower ℚ ℚ_[p.1] C := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact (RingHom.map_rat_algebraMap (algebraMap ℚ_[p.1] C) x).symm
  letI : ContinuousSMul Qr C := {
    continuous_smul := by
      change Continuous (fun x : Qr × C => Module33.completionMap v w x.1 * x.2)
      exact ((Module33.continuous_completionMap v w).comp continuous_fst).mul continuous_snd }
  let z := IsCyclotomicExtension.zeta (p.1^(a+1)) ℚ F
  let S := IntermediateField.adjoin ℚ_[p.1] ({algebraMap F C z} : Set C)
  let S0 : Subalgebra ℚ F :=
    (S.toSubalgebra.restrictScalars ℚ).comap (Algebra.algHom ℚ F C)
  have hz : IsPrimitiveRoot z (p.1^(a+1)) :=
    IsCyclotomicExtension.zeta_spec _ _ _
  have hzmem : z ∈ S0 := by
    change algebraMap F C z ∈ S
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have htop : Algebra.adjoin ℚ ({z} : Set F) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hz
  have hle : Algebra.adjoin ℚ ({z} : Set F) ≤ S0 := by
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact hx.symm ▸ hzmem
  have hglobal : ∀ x : F, algebraMap F C x ∈ S := by
    intro x
    have hx : x ∈ Algebra.adjoin ℚ ({z} : Set F) := by rw [htop]; trivial
    exact hle hx
  let P : Submodule Qr C :=
    { carrier := (S : Set C)
      zero_mem' := S.zero_mem
      add_mem' := fun hx hy => S.add_mem hx hy
      smul_mem' := by
        intro r x hx
        obtain ⟨q, rfl⟩ := (Module38.rationalCompletionEquiv v p).surjective r
        change algebraMap Qr C ((Module38.rationalCompletionEquiv v p) q) * x ∈ S
        have he : algebraMap Qr C ((Module38.rationalCompletionEquiv v p) q) =
            algebraMap ℚ_[p.1] C q := rfl
        rw [he]
        exact S.mul_mem (S.algebraMap_mem q) hx }
  have hd : Dense (P : Set C) := (w.denseRange_algebraMap F).mono (by
    rintro _ ⟨x, rfl⟩
    exact hglobal x)
  have hc : IsClosed (P : Set C) := P.closed_of_finiteDimensional
  have hu : (P : Set C) = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  change S = ⊤
  apply top_unique
  intro x _
  change x ∈ (P : Set C)
  rw [hu]
  trivial

/-- Transfer the previously proved exact completion degree to the
field generated by ANY primitive root in the chosen ambient local
field. Cyclotomic extensions of a given order are isomorphic. -/
theorem actual_local_root_adjoin_degree
    (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
    {M : Type*} [Field M] [Algebra ℚ_[p.1] M]
    (z : M) (hz : IsPrimitiveRoot z (p.1^(a+1))) :
    Module.finrank ℚ_[p.1] (IntermediateField.adjoin ℚ_[p.1] ({z} : Set M)) =
      (p.1^(a+1)).totient := by
  let C := w.adicCompletion F
  letI : Algebra ℚ_[p.1] C := (Module38.padicEmbedding w p).toAlgebra
  let u := algebraMap F C (IsCyclotomicExtension.zeta (p.1^(a+1)) ℚ F)
  have hu : IsPrimitiveRoot u (p.1^(a+1)) :=
    (IsCyclotomicExtension.zeta_spec (p.1^(a+1)) ℚ F).map_of_injective
      (algebraMap F C).injective
  let S := IntermediateField.adjoin ℚ_[p.1] ({u} : Set C)
  let R := IntermediateField.adjoin ℚ_[p.1] ({z} : Set M)
  letI : IsCyclotomicExtension {p.1^(a+1)} ℚ_[p.1] S :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (p.1^(a+1)) ℚ_[p.1] C S hu).2 rfl
  letI : IsCyclotomicExtension {p.1^(a+1)} ℚ_[p.1] R :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (p.1^(a+1)) ℚ_[p.1] M R hz).2 rfl
  have e := IsCyclotomicExtension.algEquiv {p.1^(a+1)} ℚ_[p.1] R S
  have he : S = ⊤ := full_padic_completion_generated_by_root p a F w
  calc
    Module.finrank ℚ_[p.1] R = Module.finrank ℚ_[p.1] S := e.toLinearEquiv.finrank_eq
    _ = Module.finrank ℚ_[p.1] C := by rw [he, IntermediateField.finrank_top']
    _ = (p.1^(a+1)).totient := full_padic_completion_degree p a F w

end FullPadicDegree

end
end PaperIIClean.Module46

#print axioms PaperIIClean.Module46.completion_finrank_le_global
#print axioms PaperIIClean.Module46.completion_value_all
#print axioms PaperIIClean.Module46.normalized_order_completion
#print axioms PaperIIClean.Module46.completion_ramification_le_finrank
#print axioms PaperIIClean.Module46.real_completion_upper_bound
#print axioms PaperIIClean.Module46.real_relative_ramification
#print axioms PaperIIClean.Module46.real_completion_lower_bound
#print axioms PaperIIClean.Module46.real_completion_degree

#print axioms PaperIIClean.Module46.padic_finrank_eq_completion
#print axioms PaperIIClean.Module46.real_padic_completion_degree

#print axioms PaperIIClean.Module46.relative_ramification_over_rat
#print axioms PaperIIClean.Module46.full_padic_completion_degree

/-! Statement-level assembly for lem:cyclotomic-local-facts (LaTeX 375).
The exact root valuations and residue-character assertions remain separate
components. This declaration proves the actual simultaneous local degree
and prime assertions, without assuming local degree formulas. -/
namespace PaperIIClean.Manuscript.CyclotomicLocalFacts
open NumberField IsDedekindDomain
noncomputable section

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
variable (p : Nat.Primes) (a : ℕ)
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p.1^(a+1)} ℚ F]
local instance : NeZero (p.1^(a+1)) := ⟨pow_ne_zero _ p.2.ne_zero⟩

/-- The full and real cyclotomic primes and degrees, simultaneously.
The index a represents the manuscript exponent a+1. -/
theorem unique_primes_and_local_degrees
    (wF : HeightOneSpectrum (𝓞 F)) [wF.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
    (wK : HeightOneSpectrum (𝓞 (Module44.realCyclotomicField (p.1^(a+1)) F))) [wK.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
    (hN : 2 < p.1^(a+1)) :
    (Ideal.primesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ)) (𝓞 F)).ncard = 1 ∧
    (Ideal.primesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ)) (𝓞 (Module44.realCyclotomicField (p.1^(a+1)) F))).ncard = 1 ∧
    wF.asIdeal.ramificationIdx ℤ = (p.1^(a+1)).totient ∧
    wF.asIdeal.inertiaDeg ℤ = 1 ∧
    wK.asIdeal.ramificationIdx ℤ = (p.1^(a+1)).totient / 2 ∧
    wK.asIdeal.inertiaDeg ℤ = 1 ∧
    (letI := (Module38.padicEmbedding wF p).toAlgebra
     Module.finrank ℚ_[p.1] (wF.adicCompletion F) = (p.1^(a+1)).totient) ∧
    (letI := (Module38.padicEmbedding wK p).toAlgebra
     Module.finrank ℚ_[p.1] (wK.adicCompletion (Module44.realCyclotomicField (p.1^(a+1)) F)) = (p.1^(a+1)).totient / 2) := by
  letI : wF.asIdeal.IsPrime := wF.isPrime
  letI : wK.asIdeal.IsPrime := wK.isPrime
  exact ⟨Module40.cyclotomic_unique_prime p.1 a F,
    Module45.real_unique_prime p.1 a F,
    Module40.cyclotomic_ramification_totient p.1 a F wF.asIdeal,
    Module40.cyclotomic_inertia_one p.1 a F wF.asIdeal,
    Module45.real_ramification_exact p.1 a F wK.asIdeal hN,
    Module45.real_inertia_one p.1 a F wK.asIdeal,
    Module46.full_padic_completion_degree p a F wF,
    Module46.real_padic_completion_degree p a F wK hN⟩

end
end PaperIIClean.Manuscript.CyclotomicLocalFacts
#print axioms PaperIIClean.Manuscript.CyclotomicLocalFacts.unique_primes_and_local_degrees


/-! Relative local degree for the actual restricted cyclotomic prime.
Use the tower of ramification indices and the two independently proved
bounds on the degree of the completion, rather than assume a local
quadratic extension. -/
namespace PaperIIClean.Manuscript.RatioField
open NumberField IsDedekindDomain
noncomputable section
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p^(a+1)} ℚ F]
local instance : NeZero (p^(a+1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩

theorem cyclotomic_relative_completion_degree_two
    (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hN : 2 < p^(a+1)) :
    let v := Module33.restrictedPrime (K := Module44.realCyclotomicField (p^(a+1)) F) w
    letI := Module33.completionAlgebra v w
    Module.finrank (v.adicCompletion (Module44.realCyclotomicField (p^(a+1)) F))
      (w.adicCompletion F) = 2 := by
  let R := Module44.realCyclotomicField (p^(a+1)) F
  let v : HeightOneSpectrum (𝓞 R) := Module33.restrictedPrime w
  letI : w.asIdeal.LiesOver v.asIdeal := Module33.restrictedPrime_liesOver w
  letI := Module33.completionAlgebra v w
  change Module.finrank (v.adicCompletion R) (w.adicCompletion F) = 2
  letI : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
    Module33.restrictedPrime_above p w
  letI : v.asIdeal.IsPrime := v.isPrime
  letI : w.asIdeal.IsPrime := w.isPrime
  have hreal : v.asIdeal.ramificationIdx ℤ = Module.finrank ℚ R :=
    Module45.unique_prime_ramification p R v.asIdeal
      (Module45.real_unique_prime p a F) (Module45.real_inertia_one p a F v.asIdeal)
  have hfull : w.asIdeal.ramificationIdx ℤ = Module.finrank ℚ F := by
    rw [Module40.cyclotomic_ramification_totient p a F w.asIdeal,
      IsCyclotomicExtension.Rat.finrank (p^(a+1)) F]
  have ht := Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal w.asIdeal
  have hg := Module.finrank_mul_finrank ℚ R F
  have hidx : Module.finrank R F = 2 := Module44.real_index_two (p^(a+1)) F hN
  rw [hidx] at hg
  rw [hreal,hfull,← hg] at ht
  have he : v.asIdeal.ramificationIdx' w.asIdeal = 2 := by
    apply Nat.mul_left_cancel (show 0 < Module.finrank ℚ R from Module.finrank_pos)
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
    first | exact ht | exact ht.symm
  have hupper := Module46.completion_finrank_le_global v w
  have hlower := Module46.completion_ramification_le_finrank v w
  rw [hidx] at hupper
  rw [he] at hlower
  exact le_antisymm hupper hlower

/-- The local relative quadratic field has a nonidentity automorphism.
This uses its proved degree, not a postulated local sign character. -/
theorem cyclotomic_completion_has_involution
    (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hN : 2 < p^(a+1)) :
    let v := Module33.restrictedPrime (K := Module44.realCyclotomicField (p^(a+1)) F) w
    letI := Module33.completionAlgebra v w
    ∃ sigma : (w.adicCompletion F) ≃ₐ[v.adicCompletion (Module44.realCyclotomicField (p^(a+1)) F)] (w.adicCompletion F),
      sigma ≠ 1 := by
  let R := Module44.realCyclotomicField (p^(a+1)) F
  let v : HeightOneSpectrum (𝓞 R) := Module33.restrictedPrime w
  letI : w.asIdeal.LiesOver v.asIdeal := Module33.restrictedPrime_liesOver w
  letI := Module33.completionAlgebra v w
  let A := v.adicCompletion R
  let C := w.adicCompletion F
  change ∃ sigma : C ≃ₐ[A] C, sigma ≠ 1
  letI : Module.Finite A C := Module33.completion_finite v w
  letI : CharZero A := by
    constructor
    intro m n h
    apply (Nat.cast_injective (R := R))
    apply (algebraMap R A).injective
    simpa only [map_natCast] using h
  letI : Algebra.IsQuadraticExtension A C :=
    ⟨cyclotomic_relative_completion_degree_two p a F w hN⟩
  letI : IsGalois A C := inferInstance
  have hc : Nat.card (C ≃ₐ[A] C) = 2 := by
    rw [IsGalois.card_aut_eq_finrank]
    exact cyclotomic_relative_completion_degree_two p a F w hN
  by_contra! h
  have hs : Subsingleton (C ≃ₐ[A] C) :=
    ⟨fun g g' => (h g).trans (h g').symm⟩
  have hc' : Nat.card (C ≃ₐ[A] C) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr hs
  omega

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.cyclotomic_relative_completion_degree_two
#print axioms PaperIIClean.Manuscript.RatioField.cyclotomic_completion_has_involution


/-! Compare the actual p-adic embedding with the canonical p-adic
valuation, using the integral-ball identification of the rational
completion and the ramification power identity on all elements. -/
namespace PaperIIClean.Module38
open NumberField IsDedekindDomain WithZero
noncomputable section
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

theorem rationalCompletionEquiv_unit_ball
    (v : HeightOneSpectrum (𝓞 ℚ)) (p : Nat.Primes)
    [v.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
    (x : ℚ_[p.1]) :
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰)
      (rationalCompletionEquiv v p x) ≤ 1 ↔ Padic.mulValuation x ≤ 1 := by
  have hp := rational_prime_index v p
  subst p
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  change (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰) (e.symm x) ≤ 1 ↔ _
  have hbij := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
  have hmem : e.symm x ∈ v.adicCompletionIntegers ℚ ↔
      x ∈ PadicInt.subring (Rat.HeightOneSpectrum.primesEquiv v).1 := by
    constructor
    · intro h
      have he := hbij.mapsTo h
      change x ∈ (↑(PadicInt.subring (Rat.HeightOneSpectrum.primesEquiv v).1) : Set _) 
      simpa only [e,ContinuousAlgEquiv.apply_symm_apply] using he
    · intro h
      obtain ⟨y,hy,he⟩ := hbij.surjOn h
      have h' : e.symm x = y := e.injective (by simpa [e] using he.symm)
      rwa [h']
  rw [← HeightOneSpectrum.mem_adicCompletionIntegers, hmem, PadicInt.mem_subring_iff]
  have ht := Padic.norm_lt_norm_iff_mulValuation_lt
    (x := (1 : ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1])) (y := x)
  simpa only [norm_one,map_one,not_lt] using not_congr ht

theorem padicEmbedding_preserves_valuation_equiv
    {L : Type*} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : Nat.Primes)
    [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))] :
    (Padic.mulValuation (p := p.1)).IsEquiv
      ((Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).comap (padicEmbedding w p)) := by
  let v : HeightOneSpectrum (𝓞 ℚ) := Module33.restrictedPrime w
  letI : v.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ)) :=
    Module33.restrictedPrime_above p.1 w
  letI : w.asIdeal.LiesOver v.asIdeal := Module33.restrictedPrime_liesOver w
  apply Valuation.isEquiv_of_val_le_one
  intro x
  change Padic.mulValuation x ≤ 1 ↔
    (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰)
      (Module33.completionMap v w (rationalCompletionEquiv v p x)) ≤ 1
  rw [Module46.completion_value_all v w]
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  rw [pow_le_one_iff_of_nonneg (by exact zero_le) he]
  exact (rationalCompletionEquiv_unit_ball v p x).symm

end
end PaperIIClean.Module38
#print axioms PaperIIClean.Module38.padicEmbedding_preserves_valuation_equiv

#print axioms PaperIIClean.Module46.completion_aut_eq_one_of_global_fixed


/-! The nonidentity local automorphism is inversion on the actual
embedded cyclotomic root, hence on its primitive pth power. -/
namespace PaperIIClean.Manuscript.RatioField
open NumberField IsDedekindDomain
noncomputable section
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p^(a+1)} ℚ F]
local instance : NeZero (p^(a+1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩

theorem local_cyclotomic_inversion
    (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hN : 2 < p^(a+1)) :
    let v := Module33.restrictedPrime (K := Module44.realCyclotomicField (p^(a+1)) F) w
    letI := Module33.completionAlgebra v w
    let z := algebraMap F (w.adicCompletion F) (IsCyclotomicExtension.zeta (p^(a+1)) ℚ F)
    ∃ sigma : (w.adicCompletion F) ≃ₐ[v.adicCompletion (Module44.realCyclotomicField (p^(a+1)) F)] (w.adicCompletion F),
      sigma z = z⁻¹ ∧ sigma (z^p^a) = (z^p^a)⁻¹ ∧ sigma ≠ 1 := by
  let R := Module44.realCyclotomicField (p^(a+1)) F
  let v : HeightOneSpectrum (𝓞 R) := Module33.restrictedPrime w
  letI : w.asIdeal.LiesOver v.asIdeal := Module33.restrictedPrime_liesOver w
  letI := Module33.completionAlgebra v w
  let A := v.adicCompletion R
  let C := w.adicCompletion F
  let z₀ := IsCyclotomicExtension.zeta (p^(a+1)) ℚ F
  let z := algebraMap F C z₀
  change ∃ sigma : C ≃ₐ[A] C, sigma z = z⁻¹ ∧ sigma (z^p^a) = (z^p^a)⁻¹ ∧ sigma ≠ 1
  have hz₀ : IsPrimitiveRoot z₀ (p^(a+1)) := IsCyclotomicExtension.zeta_spec _ _ _
  have hz : IsPrimitiveRoot z (p^(a+1)) := hz₀.map_of_injective (algebraMap F C).injective
  have hz0 := hz.ne_zero (NeZero.ne (p^(a+1)))
  obtain ⟨sigma,hs⟩ := cyclotomic_completion_has_involution p a F w hN
  let t : R := ⟨z₀+z₀⁻¹, IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_singleton_iff.mpr rfl)⟩
  have hsum : algebraMap A C (algebraMap R A t) = z+z⁻¹ := by
    change Module33.completionMap v w (algebraMap R A t) = _
    rw [Module33.completionMap_algebraMap]
    change algebraMap F C (z₀+z₀⁻¹) = _
    rw [map_add,map_inv₀]
  have hf : sigma (z+z⁻¹) = z+z⁻¹ := by
    rw [← hsum,sigma.commutes]
  rw [map_add,map_inv₀] at hf
  rcases Step11.eq_or_eq_inv_of_add_inv_eq (fun h => hz0 (sigma.injective (h.trans (map_zero sigma).symm))) hz0 hf with h | h
  · exfalso
    let i : F →ₐ[ℚ] C := IsScalarTower.toAlgHom ℚ F C
    let j : F →ₐ[ℚ] C :=
      { toRingHom := sigma.toRingHom.comp (algebraMap F C)
        commutes' := by
          intro r
          change sigma (algebraMap F C (algebraMap ℚ F r)) = algebraMap ℚ C r
          rw [← IsScalarTower.algebraMap_apply ℚ F C]
          exact RingHom.map_rat_algebraMap sigma.toRingHom r }
    have hji : j = i := by
      apply AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.adjoin_primitive_root_eq_top hz₀)
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact h
    apply hs
    apply Module46.completion_aut_eq_one_of_global_fixed v w sigma
    intro y
    exact DFunLike.congr_fun hji y
  · exact ⟨sigma,h,by rw [map_pow,h,inv_pow],hs⟩

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.local_cyclotomic_inversion


/-! Lift the proved nontrivial local automorphism to the actual
absolute Galois group of the completed real cyclotomic field.
The final global decomposition embedding is a separate obligation. -/
namespace PaperIIClean.Manuscript.RatioField
open NumberField IsDedekindDomain
noncomputable section
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p^(a+1)} ℚ F]
local instance : NeZero (p^(a+1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩

theorem absolute_local_cyclotomic_inversion
    (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hN : 2 < p^(a+1)) :
    let v := Module33.restrictedPrime (K := Module44.realCyclotomicField (p^(a+1)) F) w
    letI := Module33.completionAlgebra v w
    let A := v.adicCompletion (Module44.realCyclotomicField (p^(a+1)) F)
    let C := w.adicCompletion F
    let z := algebraMap F C (IsCyclotomicExtension.zeta (p^(a+1)) ℚ F)
    let u := algebraMap C (AlgebraicClosure C) (z^p^a)
    ∃ g : AlgebraicClosure C ≃ₐ[A] AlgebraicClosure C,
      g u = u⁻¹ := by
  let R := Module44.realCyclotomicField (p^(a+1)) F
  let v : HeightOneSpectrum (𝓞 R) := Module33.restrictedPrime w
  letI : w.asIdeal.LiesOver v.asIdeal := Module33.restrictedPrime_liesOver w
  letI := Module33.completionAlgebra v w
  let A := v.adicCompletion R
  let C := w.adicCompletion F
  let z := algebraMap F C (IsCyclotomicExtension.zeta (p^(a+1)) ℚ F)
  let M := AlgebraicClosure C
  let u := algebraMap C M (z^p^a)
  change ∃ g : M ≃ₐ[A] M, g u = u⁻¹
  letI : Module.Finite A C := Module33.completion_finite v w
  letI : CharZero A := by
    constructor
    intro m n h
    apply (Nat.cast_injective (R := R))
    apply (algebraMap R A).injective
    simpa only [map_natCast] using h
  letI : Algebra.IsQuadraticExtension A C :=
    ⟨cyclotomic_relative_completion_degree_two p a F w hN⟩
  letI : IsGalois A C := inferInstance
  letI : IsAlgClosure A M := IsAlgClosure.ofAlgebraic A C M
  obtain ⟨sigma,_,hs,_⟩ := local_cyclotomic_inversion p a F w hN
  obtain ⟨g,hg⟩ := (AlgEquiv.restrictNormalHom_surjective M :
    Function.Surjective (AlgEquiv.restrictNormalHom C :
      (M ≃ₐ[A] M) →* (C ≃ₐ[A] C))) sigma
  refine ⟨g,?_⟩
  have he := AlgEquiv.restrictNormal_commutes g C (z^p^a)
  change algebraMap C M ((AlgEquiv.restrictNormalHom C) g (z^p^a)) =
    g u at he
  rw [hg,hs,map_inv₀] at he
  exact he.symm

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.absolute_local_cyclotomic_inversion


/-! Reuse the absolute-local inversion proof to evaluate the genuine
mod-p cyclotomic character.  No nontriviality of this character is
assumed. -/
namespace PaperIIClean.Manuscript.RatioField
open NumberField IsDedekindDomain
noncomputable section
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p^(a+1)} ℚ F]
local instance : NeZero (p^(a+1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
local instance : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩

theorem absolute_local_modp_nontrivial
    (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hp : 2 < p) (hN : 2 < p^(a+1)) :
    let v := Module33.restrictedPrime (K := Module44.realCyclotomicField (p^(a+1)) F) w
    letI := Module33.completionAlgebra v w
    let A := v.adicCompletion (Module44.realCyclotomicField (p^(a+1)) F)
    let C := w.adicCompletion F
    let z := algebraMap F C (IsCyclotomicExtension.zeta (p^(a+1)) ℚ F)
    let u := algebraMap C (AlgebraicClosure C) (z^p^a)
    ∃ (hu : IsPrimitiveRoot u p) (g : AlgebraicClosure C ≃ₐ[A] AlgebraicClosure C),
      (hu.autToPow A g : ZMod p) = -1 ∧ (hu.autToPow A g : ZMod p) ≠ 1 := by
  let R := Module44.realCyclotomicField (p^(a+1)) F
  let v : HeightOneSpectrum (𝓞 R) := Module33.restrictedPrime w
  letI : w.asIdeal.LiesOver v.asIdeal := Module33.restrictedPrime_liesOver w
  letI := Module33.completionAlgebra v w
  let A := v.adicCompletion R
  let C := w.adicCompletion F
  let M := AlgebraicClosure C
  let z := algebraMap F C (IsCyclotomicExtension.zeta (p^(a+1)) ℚ F)
  let u := algebraMap C M (z^p^a)
  change ∃ (hu : IsPrimitiveRoot u p) (g : M ≃ₐ[A] M),
    (hu.autToPow A g : ZMod p) = -1 ∧ (hu.autToPow A g : ZMod p) ≠ 1
  have hz : IsPrimitiveRoot z (p^(a+1)) :=
    (IsCyclotomicExtension.zeta_spec (p^(a+1)) ℚ F).map_of_injective
      (algebraMap F C).injective
  have hu : IsPrimitiveRoot u p :=
    (Module15.prime_root_from_power p a hp hz).map_of_injective
      (algebraMap C M).injective
  obtain ⟨g,hg⟩ := absolute_local_cyclotomic_inversion p a F w hN
  have hu0 : u ≠ 0 := hu.ne_zero (NeZero.ne p)
  have hpow : u^(p-1) = u⁻¹ := by
    have hm : u^(p-1)*u = 1 := by
      rw [← pow_succ, show p-1+1=p by omega]
      exact hu.pow_eq_one
    calc
      u^(p-1) = (u^(p-1)*u)*u⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hu0,mul_one]
      _ = u⁻¹ := by rw [hm,one_mul]
  have hvalneg : (-1 : ZMod p).val = p-1 := by
    obtain ⟨n,rfl⟩ : ∃ n, p = n+1 := ⟨p-1,by omega⟩
    exact ZMod.val_neg_one n
  have hspec : u^(hu.autToPow A g : ZMod p).val = g u :=
    hu.autToPow_spec A g
  have hneg : (hu.autToPow A g : ZMod p) = -1 := by
    apply ZMod.val_injective
    apply hu.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [hspec,hvalneg,hpow]
    exact hg
  refine ⟨hu,g,hneg,?_⟩
  intro he
  have ht : (2 : ZMod p) = 0 := by linear_combination -(hneg.symm.trans he)
  have hv := congrArg ZMod.val ht
  rw [ZMod.val_two_eq_two_mod,Nat.mod_eq_of_lt hp] at hv
  simp at hv

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.absolute_local_modp_nontrivial


/-! Realize the global algebraic closure as the algebraic elements in
the chosen local algebraic closure. Restriction along this inclusion
gives the decomposition image, and preserves the action on each
algebraic element. This uses actual fields, not an abstract subgroup
with an assumed nontrivial sign. -/
namespace PaperIIClean.Manuscript.RatioField
noncomputable section
variable {R A M : Type*} [Field R] [Field A] [Field M]
  [Algebra R A] [Algebra R M] [Algebra A M] [IsScalarTower R A M]

def localToGlobalRestriction :
    (M ≃ₐ[A] M) →* (algebraicClosure R M ≃ₐ[R] algebraicClosure R M) where
  toFun g := (g.restrictScalars R).algebraicClosure
  map_one' := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rfl
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rfl

theorem localToGlobalRestriction_apply (g : M ≃ₐ[A] M)
    (x : algebraicClosure R M) :
    ((localToGlobalRestriction (R := R) (A := A) g x : algebraicClosure R M) : M) =
      g (x : M) := rfl

/-- The decomposition image in an actual global algebraic closure
contains a nontrivial action on a primitive pth root whenever the
proved local inversion moves that root. -/
theorem decomposition_image_contains_inversion
    (u : algebraicClosure R M) (hu : (u : M) ≠ (u : M)⁻¹)
    (g : M ≃ₐ[A] M) (hg : g (u : M) = (u : M)⁻¹) :
    ∃ h : algebraicClosure R M ≃ₐ[R] algebraicClosure R M,
      h ∈ (localToGlobalRestriction (R := R) (A := A) (M := M)).range ∧
      h u = u⁻¹ ∧ h u ≠ u := by
  let h := localToGlobalRestriction (R := R) (A := A) g
  have he : h u = u⁻¹ := by
    apply Subtype.ext
    exact hg
  refine ⟨h,⟨g,rfl⟩,he,?_⟩
  intro hh
  apply hu
  exact congrArg (fun x : algebraicClosure R M => (x : M)) (hh.symm.trans he)

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.localToGlobalRestriction
#print axioms PaperIIClean.Manuscript.RatioField.decomposition_image_contains_inversion


/-! Specialize the restriction construction to the genuine real
cyclotomic completion tower.  The actual primitive pth root in the
local closure is algebraic over the global field, and the local
inversion therefore moves that very root in the global closure. -/
namespace PaperIIClean.Manuscript.RatioField
open NumberField IsDedekindDomain
noncomputable section
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p^(a+1)} ℚ F]
local instance : NeZero (p^(a+1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩

/-- The canonical scalar action through the global field agrees with
the action through its real completion, by the commuting completion square. -/
theorem cyclotomic_closure_scalar_tower
    (w : HeightOneSpectrum (𝓞 F)) :
    let R := Module44.realCyclotomicField (p^(a+1)) F
    let v := Module33.restrictedPrime (K := R) w
    letI := Module33.completionAlgebra v w
    let A := v.adicCompletion R
    let C := w.adicCompletion F
    IsScalarTower R A (AlgebraicClosure C) := by
  let R := Module44.realCyclotomicField (p^(a+1)) F
  let v : HeightOneSpectrum (𝓞 R) := Module33.restrictedPrime w
  letI : w.asIdeal.LiesOver v.asIdeal := Module33.restrictedPrime_liesOver w
  letI := Module33.completionAlgebra v w
  let A := v.adicCompletion R
  let C := w.adicCompletion F
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change algebraMap C (AlgebraicClosure C) (algebraMap F C (algebraMap R F x)) =
    algebraMap C (AlgebraicClosure C) (Module33.completionMap v w (algebraMap R A x))
  rw [Module33.completionMap_algebraMap]

theorem cyclotomic_decomposition_moves_global_root
    (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hp : 2 < p) (hN : 2 < p^(a+1)) :
    let R := Module44.realCyclotomicField (p^(a+1)) F
    let v := Module33.restrictedPrime (K := R) w
    letI := Module33.completionAlgebra v w
    let A := v.adicCompletion R
    let C := w.adicCompletion F
    let M := AlgebraicClosure C
    letI : IsScalarTower R A M := cyclotomic_closure_scalar_tower p a F w
    let u := algebraMap C M ((algebraMap F C (IsCyclotomicExtension.zeta (p^(a+1)) ℚ F))^p^a)
    ∃ t : algebraicClosure R M,
      (t : M) = u ∧ IsPrimitiveRoot t p ∧
      ∃ h : algebraicClosure R M ≃ₐ[R] algebraicClosure R M,
        h ∈ (localToGlobalRestriction (R := R) (A := A) (M := M)).range ∧
        h t = t⁻¹ ∧ h t ≠ t := by
  let R := Module44.realCyclotomicField (p^(a+1)) F
  let v : HeightOneSpectrum (𝓞 R) := Module33.restrictedPrime w
  letI : w.asIdeal.LiesOver v.asIdeal := Module33.restrictedPrime_liesOver w
  letI := Module33.completionAlgebra v w
  let A := v.adicCompletion R
  let C := w.adicCompletion F
  let M := AlgebraicClosure C
  letI : IsScalarTower R A M := cyclotomic_closure_scalar_tower p a F w
  let z := algebraMap F C (IsCyclotomicExtension.zeta (p^(a+1)) ℚ F)
  let u := algebraMap C M (z^p^a)
  have hz : IsPrimitiveRoot z (p^(a+1)) :=
    (IsCyclotomicExtension.zeta_spec (p^(a+1)) ℚ F).map_of_injective
      (algebraMap F C).injective
  have hu : IsPrimitiveRoot u p :=
    (Module15.prime_root_from_power p a hp hz).map_of_injective
      (algebraMap C M).injective
  have hi : IsIntegral R u := by
    apply IsIntegral.of_pow (show 0 < p by omega)
    rw [hu.pow_eq_one]
    exact isIntegral_one
  let t : algebraicClosure R M := ⟨u,mem_algebraicClosure_iff'.mpr hi⟩
  have ht : IsPrimitiveRoot t p :=
    IsPrimitiveRoot.of_map_of_injective (f := (algebraicClosure R M).val) hu
      (algebraicClosure R M).val.injective
  obtain ⟨g,hg⟩ := absolute_local_cyclotomic_inversion p a F w hN
  refine ⟨t,rfl,ht,?_⟩
  exact decomposition_image_contains_inversion t (Module15.primitive_ne_inverse hu hp) g hg

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.cyclotomic_decomposition_moves_global_root


/-! Restriction to the embedded global closure is compatible with
the actual cyclotomic character, not just with an abstract sign. -/
namespace PaperIIClean.Manuscript.RatioField
noncomputable section
variable {R A M : Type*} [Field R] [Field A] [Field M]
  [Algebra R A] [Algebra R M] [Algebra A M] [IsScalarTower R A M]
variable (p : ℕ) [Fact (Nat.Prime p)]
local instance : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩

theorem restricted_modp_character
    (t : algebraicClosure R M) (ht : IsPrimitiveRoot t p)
    (g : M ≃ₐ[A] M) :
    let hu := ht.map_of_injective (algebraicClosure R M).val.injective
    (ht.autToPow R (localToGlobalRestriction (R := R) (A := A) g) : ZMod p) =
      (hu.autToPow A g : ZMod p) := by
  dsimp only
  let h := localToGlobalRestriction (R := R) (A := A) g
  let hu : IsPrimitiveRoot (t : M) p :=
    ht.map_of_injective (algebraicClosure R M).val.injective
  change (ht.autToPow R h : ZMod p) = (hu.autToPow A g : ZMod p)
  apply ZMod.val_injective
  apply hu.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  have hs := ht.autToPow_spec R h
  have hs' := congrArg (fun x : algebraicClosure R M => (x : M)) hs
  change (t : M)^((ht.autToPow R h : ZMod p).val) = (h t : M) at hs'
  rw [hs', hu.autToPow_spec A g]
  exact localToGlobalRestriction_apply g t

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.restricted_modp_character


/-! The two-value character assertion is proved on the actual
automorphism group and its decomposition subgroup. The input is the
fixed symmetric sum of the primitive generator (the defining real
cyclotomic field condition), not a hypothesized two-value character. -/
namespace PaperIIClean.Manuscript.RatioField
noncomputable section
variable {R M : Type*} [Field R] [Field M] [Algebra R M]
variable (p a : ℕ) [Fact (Nat.Prime p)]
local instance : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩

theorem cyclotomic_sign_on_decomposition
    (hp : 2 < p) (z : M) (hz : IsPrimitiveRoot z (p^(a+1)))
    (hsum : ∃ r : R, algebraMap R M r = z+z⁻¹)
    (D : Subgroup (M ≃ₐ[R] M))
    (hinv : ∃ g : M ≃ₐ[R] M, g ∈ D ∧ g (z^p^a) = (z^p^a)⁻¹) :
    let ht := Module15.prime_root_from_power p a hp hz
    (Set.range (fun g : M ≃ₐ[R] M => (ht.autToPow R g : ZMod p)) =
      {1,-1}) ∧
    (Set.range (fun g : D => (ht.autToPow R (g : M ≃ₐ[R] M) : ZMod p)) =
      {1,-1}) := by
  dsimp only
  let u := z^p^a
  let ht : IsPrimitiveRoot u p := Module15.prime_root_from_power p a hp hz
  have hu0 := ht.ne_zero (NeZero.ne p)
  have hz0 : z ≠ 0 := hz.ne_zero (pow_ne_zero _ (NeZero.ne p))
  have hpow : u^(p-1) = u⁻¹ := by
    have hm : u^(p-1)*u = 1 := by
      rw [← pow_succ, show p-1+1=p by omega]
      exact ht.pow_eq_one
    calc
      u^(p-1) = (u^(p-1)*u)*u⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hu0,mul_one]
      _ = u⁻¹ := by rw [hm,one_mul]
  have hvalneg : (-1 : ZMod p).val = p-1 := by
    obtain ⟨n,rfl⟩ : ∃ n, p = n+1 := ⟨p-1,by omega⟩
    exact ZMod.val_neg_one n
  have hvalone : (1 : ZMod p).val = 1 := ZMod.val_one'' (by omega)
  have hone (g : M ≃ₐ[R] M) (hg : g u = u) :
      (ht.autToPow R g : ZMod p) = 1 := by
    apply ZMod.val_injective
    apply ht.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [ht.autToPow_spec R g,hvalone,pow_one,hg]
  have hneg (g : M ≃ₐ[R] M) (hg : g u = u⁻¹) :
      (ht.autToPow R g : ZMod p) = -1 := by
    apply ZMod.val_injective
    apply ht.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [ht.autToPow_spec R g,hvalneg,hpow,hg]
  obtain ⟨r,hr⟩ := hsum
  have hvals (g : M ≃ₐ[R] M) :
      (ht.autToPow R g : ZMod p) = 1 ∨ (ht.autToPow R g : ZMod p) = -1 := by
    have hf : g (z+z⁻¹) = z+z⁻¹ := by rw [← hr,g.commutes]
    rw [map_add,map_inv₀] at hf
    rcases Step11.eq_or_eq_inv_of_add_inv_eq
      (fun h => hz0 (g.injective (h.trans (map_zero g).symm))) hz0 hf with h | h
    · exact Or.inl (hone g (by change g (z^p^a) = z^p^a; rw [map_pow,h]))
    · exact Or.inr (hneg g (by change g (z^p^a) = (z^p^a)⁻¹; rw [map_pow,h,inv_pow]))
  obtain ⟨g,hg,hgu⟩ := hinv
  have h1 := hone 1 (by rfl)
  have hm := hneg g hgu
  constructor
  · ext x
    constructor
    · rintro ⟨h,rfl⟩
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hvals h
    · intro hx
      rcases (show x=1 ∨ x=-1 by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hx) with h|h
      · exact ⟨1,h1.trans h.symm⟩
      · exact ⟨g,hm.trans h.symm⟩
  · ext x
    constructor
    · rintro ⟨h,rfl⟩
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hvals (h : M ≃ₐ[R] M)
    · intro hx
      rcases (show x=1 ∨ x=-1 by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hx) with h|h
      · exact ⟨⟨1,D.one_mem⟩,h1.trans h.symm⟩
      · exact ⟨⟨g,hg⟩,hm.trans h.symm⟩

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.cyclotomic_sign_on_decomposition


/-! Specialize the two-value result to the algebraic closure of the
real cyclotomic field inside the actual completed cyclotomic closure. -/
namespace PaperIIClean.Manuscript.RatioField
open NumberField IsDedekindDomain
noncomputable section
variable (p a : ℕ) [Fact (Nat.Prime p)]
variable (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {p^(a+1)} ℚ F]
local instance : NeZero (p^(a+1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
local instance : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩

theorem actual_decomposition_character_images
    (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (hp : 2 < p) (hN : 2 < p^(a+1)) :
    let R := Module44.realCyclotomicField (p^(a+1)) F
    let v := Module33.restrictedPrime (K := R) w
    letI := Module33.completionAlgebra v w
    let A := v.adicCompletion R
    let C := w.adicCompletion F
    let M := AlgebraicClosure C
    letI : IsScalarTower R A M := cyclotomic_closure_scalar_tower p a F w
    let D := (localToGlobalRestriction (R := R) (A := A) (M := M)).range
    ∃ (t : algebraicClosure R M) (ht : IsPrimitiveRoot t p),
      (t : M) = algebraMap C M
        ((algebraMap F C (IsCyclotomicExtension.zeta (p^(a+1)) ℚ F))^p^a) ∧
      Set.range (fun g : algebraicClosure R M ≃ₐ[R] algebraicClosure R M =>
        (ht.autToPow R g : ZMod p)) = {1,-1} ∧
      Set.range (fun g : D => (ht.autToPow R (g : algebraicClosure R M ≃ₐ[R] algebraicClosure R M) : ZMod p)) =
        {1,-1} := by
  let R := Module44.realCyclotomicField (p^(a+1)) F
  let v : HeightOneSpectrum (𝓞 R) := Module33.restrictedPrime w
  letI : w.asIdeal.LiesOver v.asIdeal := Module33.restrictedPrime_liesOver w
  letI := Module33.completionAlgebra v w
  let A := v.adicCompletion R
  let C := w.adicCompletion F
  let M := AlgebraicClosure C
  letI : IsScalarTower R A M := cyclotomic_closure_scalar_tower p a F w
  let D := (localToGlobalRestriction (R := R) (A := A) (M := M)).range
  let B := algebraicClosure R M
  let z₀ := IsCyclotomicExtension.zeta (p^(a+1)) ℚ F
  let z := algebraMap C M (algebraMap F C z₀)
  have hz : IsPrimitiveRoot z (p^(a+1)) :=
    ((IsCyclotomicExtension.zeta_spec (p^(a+1)) ℚ F).map_of_injective
      (algebraMap F C).injective).map_of_injective (algebraMap C M).injective
  have hzi : IsIntegral R z := by
    apply IsIntegral.of_pow (show 0 < p^(a+1) by positivity)
    rw [hz.pow_eq_one]
    exact isIntegral_one
  let zz : B := ⟨z,mem_algebraicClosure_iff'.mpr hzi⟩
  have hzz : IsPrimitiveRoot zz (p^(a+1)) :=
    IsPrimitiveRoot.of_map_of_injective (f := B.val) hz B.val.injective
  let t := zz^p^a
  have ht : IsPrimitiveRoot t p := Module15.prime_root_from_power p a hp hzz
  have hsum : ∃ r : R, algebraMap R B r = zz+zz⁻¹ := by
    let r : R := ⟨z₀+z₀⁻¹,IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_singleton_iff.mpr rfl)⟩
    refine ⟨r,?_⟩
    apply B.val.injective
    change algebraMap C M (algebraMap F C (z₀+z₀⁻¹)) = z+z⁻¹
    rw [map_add,map_inv₀,map_add,map_inv₀]
  obtain ⟨g,hg⟩ := absolute_local_cyclotomic_inversion p a F w hN
  have hcast : (t : M) = algebraMap C M ((algebraMap F C z₀)^p^a) := by
    change z^p^a = _
    rw [map_pow]
  have hginv : g (t : M) = (t : M)⁻¹ := by rw [hcast]; exact hg
  have hD : ∃ h : B ≃ₐ[R] B, h ∈ D ∧ h t = t⁻¹ := by
    refine ⟨localToGlobalRestriction (R := R) (A := A) g,⟨g,rfl⟩,?_⟩
    apply B.val.injective
    exact hginv
  obtain ⟨hglobal,hlocal⟩ := cyclotomic_sign_on_decomposition p a hp zz hzz hsum D hD
  exact ⟨t,ht,hcast,hglobal,hlocal⟩

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.actual_decomposition_character_images

#print axioms PaperIIClean.Module46.full_padic_completion_generated_by_root
#print axioms PaperIIClean.Module46.actual_local_root_adjoin_degree
