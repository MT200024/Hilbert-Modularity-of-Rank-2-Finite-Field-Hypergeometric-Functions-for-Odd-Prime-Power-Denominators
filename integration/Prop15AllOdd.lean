import Prop15OddModel
open AlgebraicGeometry CategoryTheory Polynomial
open PaperIIClean.Manuscript.ToricGeometry
open PaperIIExternal.DicksonQuotient PaperIIExternal.NormalizedEuler

namespace PaperIIExternal.QuotientCoordinates
noncomputable section
universe u


set_option maxHeartbeats 15000000
def oddQuotientModel (L : Type u) [Field L] [CharZero L] (N : ℕ) (hn : Odd N)
    (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1) : Prop :=
    let ho : Odd N := hn
    let hd := dickson_odd_branch_degree L N xi ho
    let hs := dickson_branch_separable_nonsingular L N (by obtain ⟨j,hj⟩ := hn; omega) xi h0 h1
    letI := dickson_smooth_projective_curve L N ((N-1)/2) xi hd hs
    letI : Fact (Irreducible (kummerPolynomial L (xi : L) N)) :=
      ⟨odd_kummer_irreducible L (xi : L) N ho⟩
    let hxi : (xi : L) ≠ 0 := by exact_mod_cast h0
    genus (gluedCurveStructure L N ((N-1)/2) xi hd) = ((N-1)/2) ∧
    topologicalKrullDim (dicksonJacobian L N ((N-1)/2) xi hd).J.left =
      (((N-1)/2 : ℕ) : WithBot ℕ∞) ∧
    ∃ f : affineCoordinateRing L N xi →+* (EulerField L (xi : L) N),
      Function.Injective f ∧
      f (affineBaseCoordinate L N xi) = quotientZ (uCoordinate L (xi : L) N) ∧
      f (AdjoinRoot.root (branchEquation L N xi)) = quotientW (uCoordinate L (xi : L) N) (eulerHyperellipticV L (xi : L) N) ((N-1)/2) ∧
      (let S := IntermediateField.adjoin L
          (Set.range f)
       Module.finrank S (EulerField L (xi : L) N) = 2 ∧
        ∀ y : (EulerField L (xi : L) N), eulerInvolution L (xi : L) N hxi y = y ↔ y ∈ S)

theorem all_odd_models (L : Type u) [Field L] [CharZero L] (N : ℕ) (hn : Odd N)
    (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1) : oddQuotientModel L N hn xi h0 h1 := by
  obtain ⟨k,rfl⟩ := hn
  have he : (2*k+1-1)/2 = k := by omega
  unfold oddQuotientModel
  have hm := odd_euler_dickson_model L xi k h0 h1
  simpa only [he] using hm
end
end PaperIIExternal.QuotientCoordinates
#print axioms PaperIIExternal.QuotientCoordinates.oddQuotientModel
#print axioms PaperIIExternal.QuotientCoordinates.all_odd_models
