import PaperIIClean.ActualPrimitiveRMField

/-! Manuscript #16/#17: derive the primitive kernel equality from the
Bezout/CRT polynomial identity, instead of supplying that equality
as a separate hypothesis. Geometric realization of the old/new
projector and faithful rational endomorphism action remain open. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open Polynomial IntermediateField
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 200000

section CRT
variable {F X : Type*} [Field F] [AddCommGroup X] [Module F X]

/-- The primitive polynomial P and old polynomial Q annihilate
the ambient space jointly. Bezout constructs the idempotent
B(T)Q(T), with image exactly ker P(T). -/
theorem crt_projector_range (T : Module.End F X) (P Q A B : Polynomial F)
    (hbez : A*P+B*Q = 1) (hann : Polynomial.aeval T (P*Q) = 0) :
    (Polynomial.aeval T (B*Q)).range = (Polynomial.aeval T P).ker := by
  have hz : (Polynomial.aeval T P) * (Polynomial.aeval T (B*Q)) = 0 := by
    rw [← map_mul]
    rw [show P*(B*Q) = B*(P*Q) by ring, map_mul, hann, mul_zero]
  have he : Polynomial.aeval T (A*P) + Polynomial.aeval T (B*Q) = 1 := by
    rw [← map_add, hbez, map_one]
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    change (Polynomial.aeval T P) ((Polynomial.aeval T (B*Q)) y) = 0
    exact DFunLike.congr_fun hz y
  · intro x hx
    have hp : (Polynomial.aeval T P) x = 0 := hx
    have hA : (Polynomial.aeval T (A*P)) x = 0 := by
      rw [map_mul, Module.End.mul_apply, hp, map_zero]
    have hsum := DFunLike.congr_fun he x
    simp only [LinearMap.add_apply, Module.End.one_apply, hA, zero_add] at hsum
    exact ⟨x,hsum⟩

/-- CRT annihilator identity for the complement itself, not just its
dimension: the old polynomial vanishes on the complementary range. -/
theorem crt_old_projector_range (T : Module.End F X) (P Q A B : Polynomial F)
    (hbez : A*P+B*Q = 1) (hann : Polynomial.aeval T (P*Q) = 0) :
    (Polynomial.aeval T (A*P)).range = (Polynomial.aeval T Q).ker := by
  apply crt_projector_range T Q P B A
  · rwa [add_comm]
  · rwa [mul_comm]

end CRT

section ActualFactor
variable {K M Fcyc : Type} [Field K] [Field M] [Algebra K M]
  [Field Fcyc] [Algebra ℚ Fcyc]
  {p : ℕ} [Fact (Nat.Prime p)]
variable (J B : AbelianVarietyData K)
variable (i : B.G ⟶ J.G) (q : J.G ⟶ B.G)
variable (TJ : J.G ⟶ J.G) (TB : B.G ⟶ B.G)
variable (m : ℕ) (hm : m ≠ 0)
variable (hs : ∀ x : GeometricPoints (M := M) B.G,
      algebraicPointsBetween J B q (algebraicPointsBetween B J i x) = m • x)
variable (hi : ∀ x : GeometricPoints (M := M) B.G,
      algebraicPointsBetween B J i (algebraicPointsBetween B B TB x) =
      algebraicPointsBetween J J TJ (algebraicPointsBetween B J i x))
variable (s : Fcyc) (hs' : IsIntegral ℚ s)

/-- Replace the kernel identification required by the existing actual
Tate RM theorem by the manuscript's CRT polynomial on the same
geometric inclusion and projection. No kernel equality or RM
minimal-polynomial equality is assumed. -/
include hm hs hi hs' in
theorem actual_primitive_minpoly_from_Bezout
    (old a b : Polynomial ℚ_[p])
    (hbez : a*((minpoly ℚ s).map (algebraMap ℚ ℚ_[p]))+b*old = 1)
    (hann : letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
      Polynomial.aeval (canonicalGeometricMap (M := M) (p := p) J J TJ)
        (((minpoly ℚ s).map (algebraMap ℚ ℚ_[p]))*old) = 0)
    (hCRT : letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
            letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
            (canonicalGeometricMap (M := M) (p := p) B J i).comp
              ((m : ℚ_[p])⁻¹ • canonicalGeometricMap (M := M) (p := p) J B q) =
              Polynomial.aeval (canonicalGeometricMap (M := M) (p := p) J J TJ) (b*old))
    (hn : letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
          Nontrivial (GeometricRationalTate (M := M) (p := p) B)) :
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    minpoly ℚ (canonicalGeometricMap (M := M) (p := p) B B TB) = minpoly ℚ s := by
  letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  apply actual_primitive_minpoly_from_CRT J B i q TJ TB m hm hs hi s hs' _ hn
  rw [hCRT]
  exact crt_projector_range _ _ old a b hbez hann

end ActualFactor
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.crt_projector_range
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.crt_old_projector_range
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actual_primitive_minpoly_from_Bezout
