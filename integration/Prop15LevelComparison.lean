import Prop15AllOdd
import Prop15KernelUnique

/-! Each odd old level separately. This does not identify the simultaneous
intersection of the norm kernels with the factor of Definition 16. -/
open PaperIIExternal PaperIIExternal.ActualRank PaperIIExternal.QuotientCoordinates
open PaperIIClean.Manuscript.ToricGeometry Polynomial
namespace PaperIIExternal.PrimitiveJacobian
universe u
set_option maxHeartbeats 15000000 in
theorem model_and_all_old_steps (L : Type u) [Field L] [CharZero L]
    (N : ℕ) (h : Odd N) (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1) :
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
  refine ⟨all_odd_models L N h xi h0 h1, ?_⟩
  intro n k hn _
  exact ⟨all_odd_models L n hn xi h0 h1,
    odd_step_universal_primitive_factor L n k hn xi h0 h1⟩
end PaperIIExternal.PrimitiveJacobian
#print axioms PaperIIExternal.PrimitiveJacobian.model_and_all_old_steps
