import RelativePicardNormDescent
import PicardNormDegreeZero

/-! Compare the two actual Picard degree models, then transport geometric
degree-zero preservation across a field extension via the canonical norm.
The geometric fibre hypotheses must subsequently be realized on the
actual Dickson curves. This is not yet the relative degree-zero functor. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u

set_option maxHeartbeats 4000000 in
theorem picard_degree_models_agree {K : Type u} [Field K]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [IsProper s]
    (hX : topologicalKrullDim X ≤ 1) (c : X.picardGroup) :
    Stacks.Picard.picardDegree s hX c =
      Stacks.Picard.ofSchemeDegree K s hX c := by
  rfl

set_option maxHeartbeats 4000000 in
theorem picard_degree_field_extension {K K' : Type u} [Field K] [Field K']
    [Algebra K K'] {X X' : Scheme.{u}}
    (s : X ⟶ Spec (.of K)) (s' : X' ⟶ Spec (.of K'))
    (g : X' ⟶ X)
    (sq : IsPullback g s' s (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    [IsProper s] [IsProper s']
    (hX : topologicalKrullDim X ≤ 1) (hX' : topologicalKrullDim X' ≤ 1)
    (c : X.picardGroup) :
    Stacks.Picard.picardDegree s' hX' (pullbackPicardHom g c) =
      Stacks.Picard.picardDegree s hX c := by
  rw [← scheme_pullback_eq_picardHom g c,
    picard_degree_models_agree, picard_degree_models_agree]
  exact Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isPullback
    K K' g s' s sq hX hX' c

set_option maxHeartbeats 4000000 in
theorem canonical_norm_degreeZero_of_algClosed_extension
    {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    [CharZero K'] [IsAlgClosed K']
    {X Y X' Y' : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    (sX' : X' ⟶ Spec (.of K')) (sY' : Y' ⟶ Spec (.of K'))
    (gX : X' ⟶ X) (gY : Y' ⟶ Y)
    (q : X ⟶ Y) (q' : X' ⟶ Y')
    (sqX : IsPullback gX sX' sX (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    (sqY : IsPullback gY sY' sY (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    (sq : IsPullback gX q' q gY)
    [IsProper sX] [IsProper sY] [IsProper sX'] [IsProper sY']
    [IsCurve K' sX'] [Smooth sX']
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (hX' : topologicalKrullDim X' ≤ 1) (hY' : topologicalKrullDim Y' ≤ 1)
    (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d]
    (hd : 0 < d) (c : X.picardGroup)
    (hc : Stacks.Picard.picardDegree sX hX c = 0) :
    Stacks.Picard.picardDegree sY hY (canonicalPicardNorm q d hd c) = 0 := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank q' d :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback sq
  have hc' : Stacks.Picard.picardDegree sX' hX' (pullbackPicardHom gX c) = 0 :=
    (picard_degree_field_extension sX sX' gX sqX hX hX' c).trans hc
  have hn := canonical_norm_degreeZero_algClosed sX' sY' hX' hY'
    q' d hd (pullbackPicardHom gX c) hc'
  calc
    Stacks.Picard.picardDegree sY hY (canonicalPicardNorm q d hd c) =
        Stacks.Picard.picardDegree sY' hY'
          (pullbackPicardHom gY (canonicalPicardNorm q d hd c)) :=
      (picard_degree_field_extension sY sY' gY sqY hY hY'
        (canonicalPicardNorm q d hd c)).symm
    _ = Stacks.Picard.picardDegree sY' hY'
          (canonicalPicardNorm q' d hd (pullbackPicardHom gX c)) :=
      congrArg (Stacks.Picard.picardDegree sY' hY')
        (canonical_norm_baseChange q q' gX gY d hd sq c)
    _ = 0 := hn

end
end PaperIIExternal.RelativeNorm
#print axioms PaperIIExternal.RelativeNorm.picard_degree_models_agree
#print axioms PaperIIExternal.RelativeNorm.picard_degree_field_extension
#print axioms PaperIIExternal.RelativeNorm.canonical_norm_degreeZero_of_algClosed_extension
