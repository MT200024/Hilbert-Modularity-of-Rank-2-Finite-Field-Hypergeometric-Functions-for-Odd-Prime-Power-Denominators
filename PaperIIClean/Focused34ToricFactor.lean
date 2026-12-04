import PaperIIClean.RaynaudTorsionAlgebra
import Mathlib

/-!
# Focused manuscript lemma #34 (lem:toric-factor)
Original LaTeX lines 2589–2617. Work with actual commutative group
schemes and finite field extensions. The geometric input is explicitly
separated from the original rank argument. This is a relative assembly,
not a construction of Neron models from Mathlib.
-/
namespace PaperIIClean.Manuscript.ToricFactor.Focus34
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
universe u

/-- The group scheme underlying an abelian variety, with its actual dimension. -/
structure AbelianVarietyData (K : Type u) [Field K] where
  G : CommGrp (Over (Spec (CommRingCat.of K)))
  proper : IsProper G.X.hom
  smooth : Smooth G.X.hom
  connected : GeometricallyConnected G.X.hom
  dim : ℕ
  dim_eq : topologicalKrullDim G.X.left = (dim : WithBot ℕ∞)

/-- A finite extension of the given field, not a numerical degree surrogate. -/
structure FiniteExtension (K : Type u) [Field K] where
  fieldType : Type u
  [instField : Field fieldType]
  [instAlgebra : Algebra K fieldType]
  finite : FiniteDimensional K fieldType

attribute [instance] FiniteExtension.instField FiniteExtension.instAlgebra

/-- Actual underlying scheme base change along the extension. -/
def baseChangedScheme {K E : Type u} [Field K] [Field E] [Algebra K E]
    (A : AbelianVarietyData K) : Scheme :=
  pullback A.G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap K E)))

/-- Semistable identity-component data. The special fibre and torus
are genuine commutative group schemes over the residue field k.
The Neron mapping-property comparison, the semiabelian exact sequence,
and the fact that rank equality makes the inclusion an isomorphism
are external geometric inputs, not consequences of this structure alone. -/
structure ReductionData (E k : Type u) [Field E] [Field k]
    (A : AbelianVarietyData E) where
  special : CommGrp (Over (Spec (CommRingCat.of k)))
  torus : CommGrp (Over (Spec (CommRingCat.of k)))
  torusInclusion : torus ⟶ special
  toricRank : ℕ
  abelianDim : ℕ
  rank_eq : topologicalKrullDim torus.X.left = (toricRank : WithBot ℕ∞)
  dimension_sum : A.dim = toricRank + abelianDim
  inclusion_iso_of_zero : abelianDim = 0 → IsIso torusInclusion

/-- Finite common semistable stage supplied by Poincare reducibility
and semistable reduction. Scheme-level base-change identifications
and a finite surjective group morphism are explicit. The equality
of toric ranks uses the cited product and isogeny results, including
stability of total toricity for the already semistable J. -/
structure CommonStage (L : Type u) [Field L]
    (J B : AbelianVarietyData L) where
  ext : FiniteExtension L
  residue : Type u
  [instResidue : Field residue]
  Jext : AbelianVarietyData ext.fieldType
  Bext : AbelianVarietyData ext.fieldType
  Cext : AbelianVarietyData ext.fieldType
  Jbase : baseChangedScheme (E := ext.fieldType) J ≅ Jext.G.X.left
  Bbase : baseChangedScheme (E := ext.fieldType) B ≅ Bext.G.X.left
  productGroup : CommGrp (Over (Spec (CommRingCat.of ext.fieldType)))
  productIso : productGroup.X ≅ Limits.prod Bext.G.X Cext.G.X
  isogeny : productGroup ⟶ Jext.G
  finiteIsogeny : IsFinite isogeny.hom.hom.hom.left
  surjIsogeny : AlgebraicGeometry.Surjective isogeny.hom.hom.hom.left
  redJ : ReductionData ext.fieldType residue Jext
  redB : ReductionData ext.fieldType residue Bext
  redC : ReductionData ext.fieldType residue Cext
  dimJ : Jext.dim = J.dim
  dimB : Bext.dim = B.dim
  dimProduct : Jext.dim = Bext.dim + Cext.dim
  rankProduct : redJ.toricRank = redB.toricRank + redC.toricRank

attribute [instance] CommonStage.instResidue

/-- The finite-residue splitting/lifting input supplies a genuine
further finite local-field extension, a finite residue extension,
and a base-change identification of the torus with the split torus
scheme Spec k'[Z^n]. Group-law compatibility and identification of
the residue extension with that of the local extension are separate
geometric comparison obligations. -/
structure SplitStage {E k : Type u} [Field E] [Field k]
    {A : AbelianVarietyData E} (R : ReductionData E k A) where
  localExt : FiniteExtension E
  residueExt : FiniteExtension k
  splitIso :
    pullback R.torus.X.hom
        (Spec.map (CommRingCat.ofHom (algebraMap k residueExt.fieldType))) ≅
      Spec (CommRingCat.of (AddMonoidAlgebra residueExt.fieldType (Fin R.toricRank → ℤ)))

/-- The original deduction from the two geometric rank identities.
Unlike the old numerical lemma, the conclusion identifies the actual
special-fibre group with the torus and preserves its full dimension. -/
theorem full_toric_rank_on_common_stage {L : Type u} [Field L]
    {J B : AbelianVarietyData L} (S : CommonStage L J B)
    (hJ : S.redJ.toricRank = S.Jext.dim) :
    S.redB.toricRank = S.Bext.dim ∧
    S.redC.toricRank = S.Cext.dim ∧
    S.redB.abelianDim = 0 ∧ S.redC.abelianDim = 0 ∧
    IsIso S.redB.torusInclusion := by
  obtain ⟨hB,hC,hBa,hCa⟩ :=
    abelian_parts_vanish S.Jext.dim S.Bext.dim S.Cext.dim
      S.redJ.toricRank S.redB.toricRank S.redC.toricRank
      S.redB.abelianDim S.redC.abelianDim S.dimProduct S.rankProduct
      hJ S.redB.dimension_sum S.redC.dimension_sum
  exact ⟨hB,hC,hBa,hCa,S.redB.inclusion_iso_of_zero hBa⟩

/-- Manuscript proof assembly relative to separately identified
literature inputs. First obtain the common finite extension, then
deduce total toricity using the rank argument, then apply the
residue-splitting/lifting theorem. No total toricity of B is an input.
The common-stage and split-stage existence hypotheses still require
clause-level correspondence with the actual local/Neron geometry. -/
theorem lemma34_relative_assembly {L : Type u} [Field L]
    (J B : AbelianVarietyData L)
    (common : Nonempty (CommonStage L J B))
    (preserve : ∀ S : CommonStage L J B,
      S.redJ.toricRank = S.Jext.dim)
    (split : ∀ S : CommonStage L J B, Nonempty (SplitStage S.redB)) :
    ∃ S : CommonStage L J B,
      S.redB.toricRank = B.dim ∧
      S.redB.abelianDim = 0 ∧ IsIso S.redB.torusInclusion ∧
      Nonempty (SplitStage S.redB) := by
  obtain ⟨S⟩ := common
  obtain ⟨hB,_,hBa,_,hi⟩ := full_toric_rank_on_common_stage S (preserve S)
  exact ⟨S,hB.trans S.dimB,hBa,hi,split S⟩

end
end PaperIIClean.Manuscript.ToricFactor.Focus34
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.full_toric_rank_on_common_stage
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.lemma34_relative_assembly
