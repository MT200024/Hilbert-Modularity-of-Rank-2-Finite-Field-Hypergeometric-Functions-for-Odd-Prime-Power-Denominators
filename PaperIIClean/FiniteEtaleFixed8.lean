import PaperIIClean.FixedLocus8
import Mathlib.RingTheory.Etale.Field

/-! On a finite-type affine chart over a field, the actual Frobenius
fixed locus has zero universal differentials. The finite-type
formally-unramified algebra over a field is formally etale and
reduced. These facts prove the local reducedness needed for simple
fixed points; gluing and the cohomology comparison remain separate. -/
namespace PaperIIClean.Manuscript.FrobeniusConvention
noncomputable section
variable (k A : Type*) [Field k] [CommRing A] [Algebra k A]

theorem fixedPower_formallyUnramified (n : ℕ) (hn : (n : A) = 0) :
    Algebra.FormallyUnramified k (A ⧸ fixedPowerIdeal A n) := by
  let B := A ⧸ fixedPowerIdeal A n
  have h : Submodule.span B (Set.range (KaehlerDifferential.D k B)) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    rw [fixedPower_differential_zero A k n hn y]
    exact Submodule.zero_mem _
  rw [KaehlerDifferential.span_range_derivation] at h
  refine ⟨⟨fun x y => ?_⟩⟩
  have hx : x = 0 := by
    have hx' := h (Submodule.mem_top (x := x))
    simpa using hx'
  have hy : y = 0 := by
    have hy' := h (Submodule.mem_top (x := y))
    simpa using hy'
  exact hx.trans hy.symm

theorem fixedPower_finite_etale_reduced [Algebra.FiniteType k A]
    (n : ℕ) (hn : (n : A) = 0) :
    Algebra.FormallyEtale k (A ⧸ fixedPowerIdeal A n) ∧
      Module.Finite k (A ⧸ fixedPowerIdeal A n) ∧
      IsReduced (A ⧸ fixedPowerIdeal A n) := by
  letI := fixedPower_formallyUnramified k A n hn
  exact ⟨Algebra.FormallyEtale.of_formallyUnramified_of_field k _,
    Algebra.FormallyUnramified.finite_of_free k _,
    Algebra.FormallyUnramified.isReduced_of_field k _⟩

end
end PaperIIClean.Manuscript.FrobeniusConvention
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.fixedPower_formallyUnramified
#print axioms PaperIIClean.Manuscript.FrobeniusConvention.fixedPower_finite_etale_reduced
