import PaperIIClean.CompletedCuspParity
import NormalizedEulerInvolution

/-! Compare the actual old affine ring homomorphism with U ↦ U^p.
The map below is evaluated over the original coefficient field. -/
namespace PaperIIExternal.QuotientCoordinates
open Polynomial PaperIIClean PaperIIClean.Manuscript.ToricGeometry
open PaperIIExternal.DicksonQuotient PaperIIExternal.NormalizedEuler
noncomputable section
universe u

variable {K E : Type u} [Field K] [Field E] [CharZero K] [CharZero E]

theorem oldW (U V : E) (hu : U ≠ 0) (m k : ℕ) :
    (oldMultiplier E k).eval (quotientZ U) * quotientW U V ((2*m+1)*k+m) =
      quotientW (U^(2*k+1)) V m := by
  unfold quotientW quotientZ
  rw [← old_multiplier_eval E U hu k, ← pow_mul,
    show (2*k+1)*(m+1) = ((2*m+1)*k+m+1)+k by ring, pow_add]
  have h := pow_ne_zero ((2*m+1)*k+m+1) hu
  have h' := pow_ne_zero k hu
  field_simp [h,h'] <;> ring

theorem evaluate_branch (i : K →+* E) (xi : ℚ) (N : ℕ) (z w : E)
    (hw : w^2 = (Module42.manuscriptBranch E N xi).eval z) :
    ∃ f : affineCoordinateRing K N xi →+* E,
      (∀ P : K[X], f (AdjoinRoot.of (branchEquation K N xi) P) = (P.map i).eval z) ∧
      f (AdjoinRoot.root (branchEquation K N xi)) = w := by
  have e : (branchEquation K N xi).eval₂ (eval₂RingHom i z) w = 0 := by
    unfold branchEquation
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, coe_eval₂RingHom,
      eval₂_eq_eval_map, Module42.manuscriptBranch_map, hw, sub_self]
  refine ⟨AdjoinRoot.lift (eval₂RingHom i z) w e, ?_, AdjoinRoot.lift_root e⟩
  intro P
  rw [AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_eq_eval_map]

/-- Both coordinates of the actual old-denominator morphism, evaluated
on a generic solution of the Euler hyperelliptic equation. -/
theorem old_affine_coordinates (i : K →+* E) (xi : ℚ) (m k : ℕ)
    (U V : E) (hu : U ≠ 0)
    (hv : V^2 = (U^((2*m+1)*(2*k+1)))^2 +
      2*(1-2*(xi : E))*U^((2*m+1)*(2*k+1)) + 1) :
    let n := 2*m+1
    let N := n*(2*k+1)
    ∃ f : affineCoordinateRing K N xi →+* E,
      f (affineBaseCoordinate K N xi) = quotientZ U ∧
      f (AdjoinRoot.root (branchEquation K N xi)) = quotientW U V (n*k+m) ∧
      f (oldAffineRingMap K n k xi (affineBaseCoordinate K n xi)) =
        quotientZ (U^(2*k+1)) ∧
      f (oldAffineRingMap K n k xi (AdjoinRoot.root (branchEquation K n xi))) =
        quotientW (U^(2*k+1)) V m := by
  let n := 2*m+1
  let N := n*(2*k+1)
  have hN : N = 2*(n*k+m)+1 := by unfold N n; ring
  have hw : (quotientW U V (n*k+m))^2 =
      (Module42.manuscriptBranch E N xi).eval (quotientZ U) := by
    change V^2 = (U^N)^2 + 2*(1-2*(xi : E))*U^N + 1 at hv
    rw [hN] at hv ⊢
    unfold Module42.manuscriptBranch
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add]
    exact dickson_quotient_equation (xi : E) U V (n*k+m) hu hv
  obtain ⟨f,hf,hr⟩ := evaluate_branch i xi N (quotientZ U) _ hw
  refine ⟨f, ?_, hr, ?_, ?_⟩
  · unfold affineBaseCoordinate
    rw [hf, Polynomial.map_X, eval_X]
  · rw [(old_affine_ring_map_coordinates K n k xi).1]
    change f (AdjoinRoot.of (branchEquation K N xi) (Module26.D K (2*k+1))) = _
    rw [hf, old_dickson_map]
    unfold quotientZ
    rw [Module26.D_eval U hu, inv_pow]
  · rw [(old_affine_ring_map_coordinates K n k xi).2, oldAffineRoot, map_mul]
    change f (AdjoinRoot.of (branchEquation K N xi) (oldMultiplier K k)) *
      f (AdjoinRoot.root (branchEquation K N xi)) = _
    rw [hf, hr, old_multiplier_map]
    exact oldW U V hu m k

section Actual
variable (L : Type u) [Field L] [CharZero L] (xi : ℚ) (m k : ℕ)
variable [Fact (Irreducible (kummerPolynomial L (xi : L) ((2*m+1)*(2*k+1))))]
local notation "F₀" => EulerField L (xi : L) ((2*m+1)*(2*k+1))
local notation "U₀" => uCoordinate L (xi : L) ((2*m+1)*(2*k+1))
local notation "V₀" => eulerHyperellipticV L (xi : L) ((2*m+1)*(2*k+1))

theorem concrete_old_affine_coordinates :
    ∃ f : affineCoordinateRing L ((2*m+1)*(2*k+1)) xi →+* F₀,
      f (affineBaseCoordinate L ((2*m+1)*(2*k+1)) xi) = quotientZ U₀ ∧
      f (AdjoinRoot.root (branchEquation L ((2*m+1)*(2*k+1)) xi)) = quotientW U₀ V₀ ((2*m+1)*k+m) ∧
      f (oldAffineRingMap L (2*m+1) k xi (affineBaseCoordinate L (2*m+1) xi)) =
        quotientZ (U₀^(2*k+1)) ∧
      f (oldAffineRingMap L (2*m+1) k xi (AdjoinRoot.root (branchEquation L (2*m+1) xi))) =
        quotientW (U₀^(2*k+1)) V₀ m := by
  letI : CharZero F₀ := ⟨fun a b h => Nat.cast_injective (R := L)
    ((algebraMap L F₀).injective (by simpa only [map_natCast] using h))⟩
  have hv := eulerHyperellipticV_sq L (xi : L) ((2*m+1)*(2*k+1))
  rw [map_ratCast] at hv
  exact old_affine_coordinates (algebraMap L F₀) xi m k U₀ V₀
    (uCoordinate_ne_zero L (xi : L) ((2*m+1)*(2*k+1)) (by positivity)) hv

end Actual

section Fixed
set_option maxHeartbeats 6000000
variable (L : Type u) [Field L] [CharZero L] (xi : ℚ) (k : ℕ)
variable [Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1)))]
local notation "A" => EulerField L (xi : L) (2*k+1)
local notation "u₁" => uCoordinate L (xi : L) (2*k+1)
local notation "v₁" => eulerHyperellipticV L (xi : L) (2*k+1)

/-- The images of the two generators of the actual affine model
generate precisely the fixed field. No abstract action is assumed. -/
theorem affine_generators_fixed_field (hxi : (xi : L) ≠ 0) :
    ∃ f : affineCoordinateRing L (2*k+1) xi →+* A,
      f (affineBaseCoordinate L (2*k+1) xi) = quotientZ u₁ ∧
      f (AdjoinRoot.root (branchEquation L (2*k+1) xi)) = quotientW u₁ v₁ k ∧
      (let S := IntermediateField.adjoin L
          ({f (affineBaseCoordinate L (2*k+1) xi),
            f (AdjoinRoot.root (branchEquation L (2*k+1) xi))} : Set A)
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
  refine ⟨f,hz,hr,?_⟩
  have e : IntermediateField.adjoin L
      ({f (affineBaseCoordinate L (2*k+1) xi),
        f (AdjoinRoot.root (branchEquation L (2*k+1) xi))} : Set A) =
      IntermediateField.adjoin L ({quotientZ u₁, quotientW u₁ v₁ k} : Set A) := by
    rw [hz,hr]
  -- Transport one predicate on intermediate fields. Rewriting underneath
  -- finrank would also have to transport its dependent module instances.
  let R : IntermediateField L A → Prop := fun S =>
    Module.finrank S A = 2 ∧
      ∀ y : A, eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ y ∈ S
  have hfixed : R (IntermediateField.adjoin L
      ({quotientZ u₁, quotientW u₁ v₁ k} : Set A)) := ⟨fixed.1, fixed.2.1⟩
  exact (congrArg R e).mpr hfixed

end Fixed
end
end PaperIIExternal.QuotientCoordinates

#print axioms PaperIIExternal.QuotientCoordinates.oldW
#print axioms PaperIIExternal.QuotientCoordinates.evaluate_branch
#print axioms PaperIIExternal.QuotientCoordinates.old_affine_coordinates
#print axioms PaperIIExternal.QuotientCoordinates.concrete_old_affine_coordinates
#print axioms PaperIIExternal.QuotientCoordinates.affine_generators_fixed_field
