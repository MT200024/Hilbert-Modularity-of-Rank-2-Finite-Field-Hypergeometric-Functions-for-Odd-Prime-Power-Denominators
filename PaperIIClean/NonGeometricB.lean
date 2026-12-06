import PaperIIClean.AbsoluteIrreducibility19
import PaperIIClean.ProjectorPairing23
import PaperIIClean.LocalFieldLattice24
import PaperIIClean.ResidualSemisimpleDescent
import PaperIIClean.ResidualFrobeniusDensity

/-! #19, #23, #24, #2: representation theory conditional on the
actual geometric purity, trace and polarization inputs. -/
namespace PaperIIClean.NonGeometric.B
theorem sign_eigenvalues_of_det {k : Type*} [Field k]
    (a b : k) (ha : a*a = 1) (hb : b*b = 1)
    (hd : a*b = -1) (hchar : (1 : k) ≠ -1) :
    (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by
  have h : (a - 1)*(a + 1) = 0 := by linear_combination ha
  rcases mul_eq_zero.mp h with h | h
  · have h' : a = 1 := sub_eq_zero.mp h
    left
    refine ⟨h', ?_⟩
    simpa [h'] using hd
  · have h' : a = -1 := by linear_combination h
    right
    refine ⟨h', ?_⟩
    rw [h'] at hd
    exact neg_injective (by simpa using hd)
theorem sign_twist_swaps {k : Type*} [CommRing k] (d : k) (h : d*d = 1) :
    (d*1, d*d) = (d, 1) := by simp [h]
end PaperIIClean.NonGeometric.B
