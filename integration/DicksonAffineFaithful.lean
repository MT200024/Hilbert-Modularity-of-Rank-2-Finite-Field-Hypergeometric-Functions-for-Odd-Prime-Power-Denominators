import DicksonEulerCoordinates
import Mathlib.RingTheory.Algebraic.Integral

/-! Injectivity and generation for the invariant affine model. -/
namespace PaperIIExternal.QuotientCoordinates
set_option maxHeartbeats 6000000
open Polynomial PaperIIClean PaperIIClean.Manuscript.ToricGeometry
open PaperIIExternal.DicksonQuotient PaperIIExternal.NormalizedEuler
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K]

section Transcendence
variable (xi : K) (N : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi N))]
local notation "E" => EulerField K xi N
local notation "U" => uCoordinate K xi N
local notation "V" => eulerHyperellipticV K xi N

theorem quotientZ_transcendental (hN : N ≠ 0) (hxi : xi ≠ 0) :
    Transcendental K (quotientZ U) := by
  letI : CharZero E := ⟨fun a b h => Nat.cast_injective (R := K)
    ((algebraMap K E).injective (by simpa only [map_natCast] using h))⟩
  intro hz
  have hu := uCoordinate_ne_zero K xi N hN
  have hc : algebraMap K E xi ≠ 0 :=
    fun e => hxi ((algebraMap K E).injective (e.trans (map_zero _).symm))
  have h2 : IsAlgebraic K (2 : E) := by
    simpa using (isAlgebraic_natCast (R := K) (A := E) 2)
  have h4 : IsAlgebraic K (4 : E) := by
    simpa using (isAlgebraic_natCast (R := K) (A := E) 4)
  have h1 : IsAlgebraic K (1 : E) := isAlgebraic_one
  have hd : IsAlgebraic K (U-U⁻¹) := by
    apply IsAlgebraic.of_pow (by decide : 0 < (2 : ℕ))
    have eq : (U-U⁻¹)^2 = (quotientZ U)^2 - 4 := by
      unfold quotientZ
      field_simp [hu] <;> ring
    rw [eq]
    exact (hz.pow 2).sub h4
  have huAlg : IsAlgebraic K U := by
    have eq : (quotientZ U + (U-U⁻¹)) * (2 : E)⁻¹ = U := by
      unfold quotientZ
      field_simp <;> ring
    exact eq ▸ (hz.add hd).mul h2.inv
  have hxiAlg : IsAlgebraic K (algebraMap K E xi) := isAlgebraic_algebraMap xi
  have hv : IsAlgebraic K V := by
    apply IsAlgebraic.of_pow (by decide : 0 < (2 : ℕ))
    rw [eulerHyperellipticV_sq]
    exact (((huAlg.pow N).pow 2).add
      ((h2.mul (h1.sub (h2.mul hxiAlg))).mul (huAlg.pow N))).add h1
  have hx : IsAlgebraic K (xCoordinate K xi N) := by
    have eq : (V + (1+U^N)) * (2 * algebraMap K E xi)⁻¹ = xCoordinate K xi N := by
      unfold eulerHyperellipticV
      rw [sub_add_cancel, mul_comm (2 * algebraMap K E xi), mul_assoc,
        mul_inv_cancel₀ (mul_ne_zero (by norm_num) hc), mul_one]
    exact eq ▸ (hv.add (h1.add (huAlg.pow N))).mul (h2.mul hxiAlg).inv
  let f := AdjoinRoot.ofAlgHom K (kummerPolynomial K xi N)
  exact RatFunc.transcendental_X (K := K)
    ((isAlgebraic_algHom_iff f f.injective (a := RatFunc.X)).mp hx)
end Transcendence

theorem affine_evaluation_injective {E : Type u} [Field E] [Algebra K E]
    (N : ℕ) (xi : ℚ) [IsDomain (affineCoordinateRing K N xi)]
    (z : E) (hz : Transcendental K z)
    (f : affineCoordinateRing K N xi →+* E)
    (hf : ∀ P : K[X], f (AdjoinRoot.of (branchEquation K N xi) P) =
      (P.map (algebraMap K E)).eval z) :
    Function.Injective f := by
  letI : Algebra.IsIntegral K[X] (affineCoordinateRing K N xi) :=
    AdjoinRoot.isIntegral_of_monic (branchEquation_monic K N xi)
  apply (injective_iff_map_eq_zero f).2
  intro b hb
  by_contra hne
  have hAlg : IsAlgebraic K[X] b := (Algebra.IsIntegral.isIntegral b).isAlgebraic
  obtain ⟨r,hr,c,hc⟩ := hAlg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
  have hzero : f (AdjoinRoot.of (branchEquation K N xi) r) = 0 := by
    change f (algebraMap K[X] (affineCoordinateRing K N xi) r) = 0
    rw [hc, map_mul, hb, zero_mul]
  apply hr
  apply (transcendental_iff_injective.mp hz)
  rw [map_zero, Polynomial.aeval_def, eval₂_eq_eval_map, ← hf, hzero]

theorem generated_field {E : Type u} [Field E] [Algebra K E]
    (N : ℕ) (xi : ℚ) (z : E) (f : affineCoordinateRing K N xi →+* E)
    (hf : ∀ P : K[X], f (AdjoinRoot.of (branchEquation K N xi) P) =
      (P.map (algebraMap K E)).eval z) :
    IntermediateField.adjoin K (Set.range f) =
      IntermediateField.adjoin K ({f (affineBaseCoordinate K N xi),
        f (AdjoinRoot.root (branchEquation K N xi))} : Set E) := by
  let S := IntermediateField.adjoin K ({f (affineBaseCoordinate K N xi),
    f (AdjoinRoot.root (branchEquation K N xi))} : Set E)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    change f a ∈ S
    have hz : f (AdjoinRoot.of (branchEquation K N xi) X) ∈ S :=
      IntermediateField.subset_adjoin K _ (by simp [affineBaseCoordinate])
    have hw : f (AdjoinRoot.root (branchEquation K N xi)) ∈ S :=
      IntermediateField.subset_adjoin K _ (by simp)
    have hbase (P : K[X]) : f (AdjoinRoot.of (branchEquation K N xi) P) ∈ S := by
      induction P using Polynomial.induction_on' with
      | add p q hp hq => simpa only [map_add] using S.add_mem hp hq
      | monomial n c =>
        have hc : f (AdjoinRoot.of (branchEquation K N xi) (C c)) ∈ S := by
          rw [hf, Polynomial.map_C, eval_C]
          exact S.algebraMap_mem c
        rw [← C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow]
        exact S.mul_mem hc (_root_.pow_mem hz n)
    refine AdjoinRoot.induction_on (branchEquation K N xi) a ?_
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using S.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact S.mul_mem (hbase c) (_root_.pow_mem hw n)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> exact IntermediateField.subset_adjoin K _ ⟨_,rfl⟩

section Fixed
variable (L : Type u) [Field L] [CharZero L] (xi : ℚ) (k : ℕ)
variable [Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1)))]
local notation "A" => EulerField L (xi : L) (2*k+1)
local notation "u₁" => uCoordinate L (xi : L) (2*k+1)
local notation "v₁" => eulerHyperellipticV L (xi : L) (2*k+1)

/-- The images of the two generators of the actual affine model
generate precisely the fixed field. No abstract action is assumed. -/
theorem faithful_affine_fixed_field (hxi : (xi : L) ≠ 0)
    (hsep : (Module42.manuscriptBranch L (2*k+1) xi).Separable)
    (hpos : 0 < (Module42.manuscriptBranch L (2*k+1) xi).natDegree) :
    ∃ f : affineCoordinateRing L (2*k+1) xi →+* A,
      Function.Injective f ∧
      f (affineBaseCoordinate L (2*k+1) xi) = quotientZ u₁ ∧
      f (AdjoinRoot.root (branchEquation L (2*k+1) xi)) = quotientW u₁ v₁ k ∧
      (let S := IntermediateField.adjoin L
          (Set.range f)
       Module.finrank S A = 2 ∧
        ∀ y : A, eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ y ∈ S) := by
  letI : CharZero A := ⟨fun a b h => Nat.cast_injective (R := L)
    ((algebraMap L A).injective (by simpa only [map_natCast] using h))⟩
  have fixed := actual_euler_fixed_field L (xi : L) k hxi
  have hw : (quotientW u₁ v₁ k)^2 =
      (Module42.manuscriptBranch A (2*k+1) xi).eval (quotientZ u₁) := by
    unfold Module42.manuscriptBranch
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add]
    have eq := fixed.2.2
    -- Match the two definitions of V before rewriting the scalar in the RHS.
    change (quotientW u₁ v₁ k)^2 =
      (quotientZ u₁-2)*((Module26.D A (2*k+1)).eval (quotientZ u₁)+
        2-4*algebraMap L A (xi : L)) at eq
    rw [map_ratCast] at eq
    exact eq
  obtain ⟨f,hf,hr⟩ := evaluate_branch (algebraMap L A) xi (2*k+1) _ _ hw
  have hz : f (affineBaseCoordinate L (2*k+1) xi) = quotientZ u₁ := by
    unfold affineBaseCoordinate
    rw [hf, Polynomial.map_X, eval_X]
  letI := affine_coordinate_isDomain_of_separable L (2*k+1) xi hsep hpos
  have inj := affine_evaluation_injective L (2*k+1) xi (quotientZ u₁)
    (quotientZ_transcendental L (xi : L) (2*k+1) (by omega) hxi) f hf
  refine ⟨f,inj,hz,hr,?_⟩
  have e := generated_field L (2*k+1) xi (quotientZ u₁) f hf
  rw [hz,hr] at e
  -- Transport one predicate on intermediate fields. Rewriting underneath
  -- finrank would also have to transport its dependent module instances.
  let R : IntermediateField L A → Prop := fun S =>
    Module.finrank S A = 2 ∧
      ∀ y : A, eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ y ∈ S
  have hfixed : R (IntermediateField.adjoin L
      ({quotientZ u₁, quotientW u₁ v₁ k} : Set A)) := ⟨fixed.1, fixed.2.1⟩
  exact (congrArg R e).mpr hfixed

end Fixed

section PrimePower
variable (L : Type u) [Field L] [CharZero L] (xi : ℚ) (k : ℕ)

theorem prime_power_affine_fixed_field (p a : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (ha : a ≠ 0) (hk : 2*k+1 = p^a)
    (hxi : (xi : L) ≠ 0)
    (hsep : (Module42.manuscriptBranch L (2*k+1) xi).Separable)
    (hpos : 0 < (Module42.manuscriptBranch L (2*k+1) xi).natDegree) :
    letI : Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1))) :=
      ⟨by rw [hk]; exact primePower_irreducible L (xi : L) p a hp hp2 ha⟩
    ∃ f : affineCoordinateRing L (2*k+1) xi →+* (EulerField L (xi : L) (2*k+1)),
      Function.Injective f ∧
      f (affineBaseCoordinate L (2*k+1) xi) = quotientZ (uCoordinate L (xi : L) (2*k+1)) ∧
      f (AdjoinRoot.root (branchEquation L (2*k+1) xi)) = quotientW (uCoordinate L (xi : L) (2*k+1)) (eulerHyperellipticV L (xi : L) (2*k+1)) k ∧
      (let S := IntermediateField.adjoin L
          (Set.range f)
       Module.finrank S (EulerField L (xi : L) (2*k+1)) = 2 ∧
        ∀ y : EulerField L (xi : L) (2*k+1), eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ y ∈ S) := by
  letI : Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1))) :=
    ⟨by rw [hk]; exact primePower_irreducible L (xi : L) p a hp hp2 ha⟩
  exact faithful_affine_fixed_field L xi k hxi hsep hpos

end PrimePower
end
end PaperIIExternal.QuotientCoordinates

#print axioms PaperIIExternal.QuotientCoordinates.quotientZ_transcendental
#print axioms PaperIIExternal.QuotientCoordinates.affine_evaluation_injective
#print axioms PaperIIExternal.QuotientCoordinates.generated_field
#print axioms PaperIIExternal.QuotientCoordinates.faithful_affine_fixed_field
#print axioms PaperIIExternal.QuotientCoordinates.prime_power_affine_fixed_field
