import DicksonAffineFaithful
import Prop15Fractions
namespace PaperIIExternal.QuotientCoordinates
set_option maxHeartbeats 6000000
open Polynomial PaperIIClean PaperIIClean.Manuscript.ToricGeometry
open PaperIIExternal.DicksonQuotient PaperIIExternal.NormalizedEuler
noncomputable section
universe u
section Fixed
variable (L : Type u) [Field L] [CharZero L] (xi : ℚ) (k : ℕ)
variable [Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1)))]
local notation "A" => EulerField L (xi : L) (2*k+1)
local notation "u₁" => uCoordinate L (xi : L) (2*k+1)
local notation "v₁" => eulerHyperellipticV L (xi : L) (2*k+1)

/-- The images of the two generators of the actual affine model
generate precisely the fixed field. No abstract action is assumed. -/
theorem fixed_functions_are_fractions (hxi : (xi : L) ≠ 0)
    (hsep : (Module42.manuscriptBranch L (2*k+1) xi).Separable)
    (hpos : 0 < (Module42.manuscriptBranch L (2*k+1) xi).natDegree) :
    ∃ f : affineCoordinateRing L (2*k+1) xi →+* A,
      Function.Injective f ∧
      f (affineBaseCoordinate L (2*k+1) xi) = quotientZ u₁ ∧
      f (AdjoinRoot.root (branchEquation L (2*k+1) xi)) = quotientW u₁ v₁ k ∧
      (let S := IntermediateField.adjoin L
          (Set.range f)
       Module.finrank S A = 2 ∧
        ∀ y : A, eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ ∃ a b, f b ≠ 0 ∧ y = f a / f b) := by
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
  have hg : R (IntermediateField.adjoin L (Set.range f)) := (congrArg R e).mpr hfixed
  have base (c : L) : ∃ a, f a = algebraMap L A c := by
    refine ⟨AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c), ?_⟩
    rw [hf, Polynomial.map_C, eval_C]
  exact ⟨hg.1,fun y => (hg.2 y).trans (PaperIIExternal.Prop15.fractions_of_image f base y)⟩

end Fixed
end
end PaperIIExternal.QuotientCoordinates
#print axioms PaperIIExternal.QuotientCoordinates.fixed_functions_are_fractions
