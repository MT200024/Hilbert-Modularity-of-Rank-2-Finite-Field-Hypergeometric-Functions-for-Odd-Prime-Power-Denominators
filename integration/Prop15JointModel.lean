import Prop15LevelComparison
import Prop15AffineFractions
open PaperIIExternal.NormalizedEuler PaperIIExternal.DicksonQuotient
open PaperIIExternal PaperIIExternal.ActualRank PaperIIExternal.QuotientCoordinates
open PaperIIClean.Manuscript.ToricGeometry Polynomial
namespace PaperIIExternal.PrimitiveJacobian
universe u
set_option maxHeartbeats 20000000
theorem joint_model_and_old_steps (L : Type u) [Field L] [CharZero L]
    (k : ℕ) (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1) :
    let N := 2*k+1
    let h : Odd N := ⟨k,rfl⟩
    letI : Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1))) :=
      ⟨odd_kummer_irreducible L (xi : L) N h⟩
    let hxi : (xi : L) ≠ 0 := by exact_mod_cast h0
    (∃ f : affineCoordinateRing L (2*k+1) xi →+* (EulerField L (xi : L) (2*k+1)),
      Function.Injective f ∧
      f (affineBaseCoordinate L (2*k+1) xi) = quotientZ (uCoordinate L (xi : L) (2*k+1)) ∧
      f (AdjoinRoot.root (branchEquation L (2*k+1) xi)) = quotientW (uCoordinate L (xi : L) (2*k+1)) (eulerHyperellipticV L (xi : L) (2*k+1)) k ∧
      (let S := IntermediateField.adjoin L
          (Set.range f)
       Module.finrank S (EulerField L (xi : L) (2*k+1)) = 2 ∧
        ∀ y : (EulerField L (xi : L) (2*k+1)), eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ ∃ a b, f b ≠ 0 ∧ y = f a / f b)) ∧
    oddQuotientModel L N h xi h0 h1 ∧
    ∀ (n k : ℕ) (hn : Odd n), N = n*(2*k+1) →
      oddQuotientModel L n hn xi h0 h1 ∧
    let hN : Odd (n*(2*k+1)) := hn.mul (show Odd (2*k+1) from ⟨k,rfl⟩)
    let hd := dickson_odd_branch_degree L (n*(2*k+1)) xi hN
    let he := dickson_odd_branch_degree L n xi hn
    let ht := dickson_branch_separable_nonsingular L n (by obtain ⟨b,hb⟩ := hn; omega) xi h0 h1
    let hs := dickson_branch_separable_nonsingular L (n*(2*k+1))
      (Nat.mul_pos (by obtain ⟨b,hb⟩ := hn; omega) (by omega)) xi h0 h1
    hasUniversalPrimitiveFactor
      (actualDicksonNormInput L n k ((n*(2*k+1)-1)/2) ((n-1)/2) xi hd he hs ht) := by
  let h : Odd (2*k+1) := ⟨k,rfl⟩
  letI : Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1))) :=
    ⟨odd_kummer_irreducible L (xi : L) (2*k+1) h⟩
  have hs := dickson_branch_separable_nonsingular L (2*k+1) (by omega) xi h0 h1
  have hd := dickson_odd_branch_degree L (2*k+1) xi h
  have pos : 0 < (PaperIIClean.Module42.manuscriptBranch L (2*k+1) xi).natDegree := by
    rw [hd]
    omega
  exact ⟨fixed_functions_are_fractions L xi k (by exact_mod_cast h0) hs pos,
    model_and_all_old_steps L (2*k+1) h xi h0 h1⟩
end PaperIIExternal.PrimitiveJacobian
#print axioms PaperIIExternal.PrimitiveJacobian.joint_model_and_old_steps
