import PaperIIClean.ActualRaynaudQuotient

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.RaynaudNaturality
open scoped TensorProduct

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000

section Primitive
variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {p : ℕ} [Fact (Nat.Prime p)]

/-- Functoriality of the actual inclusion and projection on canonical
rational Tate modules. No independent linearity comparison is needed. -/
theorem canonicalGeometricMap_natural (A B : AbelianVarietyData K)
    (f : A.G ⟶ B.G) (g : M ≃ₐ[K] M) :
    letI := canonicalTateModule p (GeometricPoints (M := M) A.G)
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    (canonicalRationalMap p (galoisPoints B g)).comp
        (canonicalGeometricMap (M := M) (p := p) A B f) =
      (canonicalGeometricMap (M := M) (p := p) A B f).comp
        (canonicalRationalMap p (galoisPoints A g)) := by
  letI := canonicalTateModule p (GeometricPoints (M := M) A.G)
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  let a := algebraicPointsBetween (M := M) A B f
  let b := galoisPoints B g
  let c := galoisPoints A g
  have h : b.comp a = a.comp c := by
    apply AddMonoidHom.ext
    intro x
    exact geometric_points_between_natural A B f g x
  change (canonicalRationalMap p b).comp (canonicalRationalMap p a) =
    (canonicalRationalMap p a).comp (canonicalRationalMap p c)
  rw [← canonicalRationalMap_comp, ← canonicalRationalMap_comp, h]

/-- The actual cleared geometric splitting gives an idempotent with the
correct image. Constructing the geometric factor and proving the cleared
identity for the manuscript projector are still separate obligations. -/
theorem actualPrimitiveProjector
    (J B : AbelianVarietyData K) (i : B.G ⟶ J.G) (q : J.G ⟶ B.G)
    (m : ℕ) (hm : m ≠ 0)
    (h : ∀ x : GeometricPoints (M := M) B.G,
      algebraicPointsBetween J B q (algebraicPointsBetween B J i x) = m • x) :
    letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    let I := canonicalGeometricMap (M := M) (p := p) B J i
    let Q := (m : ℚ_[p])⁻¹ • canonicalGeometricMap (M := M) (p := p) J B q
    Function.Injective I ∧ (I.comp Q).range = I.range ∧
      (I.comp Q).comp (I.comp Q) = I.comp Q := by
  letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  exact split_projector_range _ _ (canonical_normalized_split p
    (algebraicPointsBetween (M := M) B J i)
    (algebraicPointsBetween (M := M) J B q) m hm h)

end Primitive
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalGeometricMap_natural
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actualPrimitiveProjector
