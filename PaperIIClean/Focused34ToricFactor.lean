import PaperIIClean.RaynaudTorsionAlgebra
import Mathlib
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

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


/-! Geometric correspondence for #34. All base changes below are
the actual pullback functors on commutative group objects. The
valuation rings and residue maps are those of the specified local
fields. Neron existence and the geometric literature inputs remain
explicit hypotheses; no admitted theorem is imported. -/
namespace PaperIIClean.Manuscript.ToricFactor.Focus34
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped ValuativeRel
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option maxRecDepth 2048

abbrev GroupOverRing (R : Type u) [CommRing R] :=
  CommGrp (Over (Spec (CommRingCat.of R)))

def groupBaseChange {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : GroupOverRing R ⥤ GroupOverRing S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom f))).mapCommGrp

/-- An extension with the specified valuations and the actual map of
valuation rings. The residue map is constructed, not chosen independently. -/
structure LocalExtension (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] where
  ext : FiniteExtension K
  [instVal : ValuativeRel ext.fieldType]
  [instTop : TopologicalSpace ext.fieldType]
  [instLocal : IsNonarchimedeanLocalField ext.fieldType]
  integers : (𝒪[K] : Type u) →+* (𝒪[ext.fieldType] : Type u)
  localMap : IsLocalHom integers
  agrees : ∀ x : 𝒪[K], (integers x : ext.fieldType) =
    algebraMap K ext.fieldType (x : K)

attribute [instance] LocalExtension.instVal LocalExtension.instTop LocalExtension.instLocal

variable {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]

def localResidueMap (E : LocalExtension K) :
    𝓀[K] →+* 𝓀[E.ext.fieldType] := by
  letI : IsLocalHom E.integers := E.localMap
  exact IsLocalRing.ResidueField.map E.integers

theorem local_residue_map_commutes (E : LocalExtension K) (x : 𝒪[K]) :
    localResidueMap E (IsLocalRing.residue (𝒪[K]) x) =
      IsLocalRing.residue (𝒪[E.ext.fieldType]) (E.integers x) := by
  letI : IsLocalHom E.integers := E.localMap
  exact IsLocalRing.ResidueField.map_residue E.integers x

/-- For a further finite extension, this is the ramification-index-one
condition on the actual maximal ideals of the two DVRs. -/
def unramifiedIntegers (E : LocalExtension K) : Prop :=
  Ideal.map E.integers (IsLocalRing.maximalIdeal (𝒪[K])) =
    IsLocalRing.maximalIdeal (𝒪[E.ext.fieldType])

abbrev genericGroup (G : GroupOverRing (𝒪[K] : Type u)) : GroupOverRing K :=
  (groupBaseChange (𝒪[K]).subtype).obj G

abbrev specialGroup (G : GroupOverRing (𝒪[K] : Type u)) : GroupOverRing 𝓀[K] :=
  (groupBaseChange (IsLocalRing.residue (𝒪[K]))).obj G

/-- Smooth separated group model with its generic fibre identified as
a group scheme, and the Neron mapping property on all smooth test
schemes. This is the interface for the cited existence theorem. -/
structure NeronModelData (A : AbelianVarietyData K) where
  model : GroupOverRing (𝒪[K] : Type u)
  smooth : Smooth model.X.hom
  separated : IsSeparated model.X.hom
  genericIso : genericGroup model ≅ A.G
  mapping :
    ∀ (T : Over (Spec (CommRingCat.of (𝒪[K] : Type u)))),
      Smooth T.hom →
      ∀ f : (Over.pullback (Spec.map (CommRingCat.ofHom (𝒪[K]).subtype))).obj T ⟶ A.G.X,
      ∃! g : T ⟶ model.X,
        (Over.pullback (Spec.map (CommRingCat.ofHom (𝒪[K]).subtype))).map g ≫
          (CommGrp.forget _).map genericIso.hom = f

/-- The identity component of the genuine special fibre, with the
open immersion as a group morphism and its exact underlying range. -/
structure NeronIdentity {A : AbelianVarietyData K} (M : NeronModelData A) where
  component : GroupOverRing 𝓀[K]
  inclusion : component ⟶ specialGroup M.model
  openImmersion : IsOpenImmersion inclusion.hom.hom.hom.left
  range_eq : Set.range inclusion.hom.hom.hom.left =
    connectedComponent ((η[(specialGroup M.model).X]).left
      (IsLocalRing.closedPoint (𝓀[K])))

/-- The semistable torus and abelian quotient belong to the actual
identity component above. Dimension additivity and the zero-quotient
criterion are the separate semiabelian geometry inputs. -/
structure GeometricReduction (A : AbelianVarietyData K) where
  neron : NeronModelData A
  identity : NeronIdentity neron
  torus : GroupOverRing 𝓀[K]
  torusInclusion : torus ⟶ identity.component
  torusClosed : IsClosedImmersion torusInclusion.hom.hom.hom.left
  abelianQuotient : AbelianVarietyData 𝓀[K]
  quotient : identity.component ⟶ abelianQuotient.G
  quotientSurj : AlgebraicGeometry.Surjective quotient.hom.hom.hom.left
  toricRank : ℕ
  rank_eq : topologicalKrullDim torus.X.left = (toricRank : WithBot ℕ∞)
  dimension_sum : A.dim = toricRank + abelianQuotient.dim
  inclusion_iso_of_zero : abelianQuotient.dim = 0 → IsIso torusInclusion

def reductionToRankData {A : AbelianVarietyData K} (R : GeometricReduction A) :
    ReductionData K 𝓀[K] A where
  special := R.identity.component
  torus := R.torus
  torusInclusion := R.torusInclusion
  toricRank := R.toricRank
  abelianDim := R.abelianQuotient.dim
  rank_eq := R.rank_eq
  dimension_sum := R.dimension_sum
  inclusion_iso_of_zero := R.inclusion_iso_of_zero

/-- Splitting is expressed by a natural isomorphism of groups of
points with units in the global sections, not a bare scheme isomorphism.
We encode the functor of points of (G_m)^n directly. -/
def splitCoordinates {k : Type u} [Field k] (n : ℕ) (G : GroupOverRing k) : Prop :=
  ∃ e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ G.X) ≃* (Fin n → (Γ(T.left, ⊤))ˣ),
    ∀ (T U : Over (Spec (CommRingCat.of k))) (f : T ⟶ U)
      (g : U ⟶ G.X) (i : Fin n),
      e T (f ≫ g) i =
        Units.map f.left.appTop.hom.toMonoidHom (e U g i)

/-- A true subquotient up to isogeny, specified by a closed subgroup,
a surjective quotient and a finite surjective isogeny of abelian
varieties over L. The complement is not part of this hypothesis. -/
def IsAbelianSubquotient (J B : AbelianVarietyData K) : Prop :=
  ∃ C D : AbelianVarietyData K,
    ∃ i : C.G ⟶ J.G, ∃ q : C.G ⟶ D.G, ∃ f : D.G ⟶ B.G,
      IsClosedImmersion i.hom.hom.hom.left ∧
      AlgebraicGeometry.Surjective q.hom.hom.hom.left ∧
      IsFinite f.hom.hom.hom.left ∧
      AlgebraicGeometry.Surjective f.hom.hom.hom.left

/-- Common semistable stage with the actual group-scheme base change
and actual product in commutative group schemes. -/
structure GeometricCommonStage (J B : AbelianVarietyData K) where
  extension : LocalExtension K
  Jext : AbelianVarietyData extension.ext.fieldType
  Bext : AbelianVarietyData extension.ext.fieldType
  Cext : AbelianVarietyData extension.ext.fieldType
  Jbase : (groupBaseChange (algebraMap K extension.ext.fieldType)).obj J.G ≅ Jext.G
  Bbase : (groupBaseChange (algebraMap K extension.ext.fieldType)).obj B.G ≅ Bext.G
  -- The pinned Mathlib has products in Grp, but no HasBinaryProduct
  -- instance for CommGrp. Specify the actual product by its group
  -- projections and the underlying binary-product universal property.
  productGroup : GroupOverRing extension.ext.fieldType
  productFst : productGroup ⟶ Bext.G
  productSnd : productGroup ⟶ Cext.G
  productLimit : IsLimit (BinaryFan.mk
    ((CommGrp.forget _).map productFst)
    ((CommGrp.forget _).map productSnd))
  isogeny : productGroup ⟶ Jext.G
  finiteIsogeny : IsFinite isogeny.hom.hom.hom.left
  surjIsogeny : AlgebraicGeometry.Surjective isogeny.hom.hom.hom.left
  redJ : GeometricReduction Jext
  redB : GeometricReduction Bext
  redC : GeometricReduction Cext
  dimJ : Jext.dim = J.dim
  dimB : Bext.dim = B.dim

/-- The original rank argument on the actual semistable data. The
rank and dimension identities are exactly the cited isogeny/product
properties; the conclusion is a group isomorphism of the special
identity component with its torus. -/
theorem geometric_rank_argument {J B : AbelianVarietyData K}
    (S : GeometricCommonStage J B)
    (hJ : S.redJ.toricRank = S.Jext.dim)
    (hD : S.Jext.dim = S.Bext.dim + S.Cext.dim)
    (hT : S.redJ.toricRank = S.redB.toricRank + S.redC.toricRank) :
    S.redB.toricRank = B.dim ∧ S.redB.abelianQuotient.dim = 0 ∧
      IsIso S.redB.torusInclusion := by
  obtain ⟨hB,_,hBa,_⟩ := abelian_parts_vanish
    S.Jext.dim S.Bext.dim S.Cext.dim
    S.redJ.toricRank S.redB.toricRank S.redC.toricRank
    S.redB.abelianQuotient.dim S.redC.abelianQuotient.dim
    hD hT hJ S.redB.dimension_sum S.redC.dimension_sum
  exact ⟨hB.trans S.dimB,hBa,S.redB.inclusion_iso_of_zero hBa⟩

/-- Focused #34 assembly, relative to the precisely typed common
semistable extension, toric rank comparison and finite splitting
inputs. The premise on J refers to its own Neron identity component.
The splitting extension uses the induced map of residue fields. -/
theorem lemma34_geometric_relative {J B : AbelianVarietyData K}
    (RJ : GeometricReduction J) (hJ : RJ.toricRank = J.dim)
    (hsub : IsAbelianSubquotient J B)
    (common : IsAbelianSubquotient J B → Nonempty (GeometricCommonStage J B))
    (preserve : ∀ S : GeometricCommonStage J B,
      RJ.toricRank = J.dim → S.redJ.toricRank = S.Jext.dim)
    (dimIsoProduct : ∀ S : GeometricCommonStage J B,
      S.Jext.dim = S.Bext.dim + S.Cext.dim)
    (rankIsoProduct : ∀ S : GeometricCommonStage J B,
      S.redJ.toricRank = S.redB.toricRank + S.redC.toricRank)
    (split : ∀ S : GeometricCommonStage J B,
      ∃ E : LocalExtension S.extension.ext.fieldType, unramifiedIntegers E ∧
        splitCoordinates S.redB.toricRank
          ((groupBaseChange (localResidueMap E)).obj S.redB.torus)) :
    ∃ S : GeometricCommonStage J B,
      S.redB.toricRank = B.dim ∧ S.redB.abelianQuotient.dim = 0 ∧
      IsIso S.redB.torusInclusion ∧
      ∃ E : LocalExtension S.extension.ext.fieldType, unramifiedIntegers E ∧
        splitCoordinates B.dim
          ((groupBaseChange (localResidueMap E)).obj S.redB.torus) := by
  obtain ⟨S⟩ := common hsub
  obtain ⟨hb,ha,hi⟩ := geometric_rank_argument S (preserve S hJ)
    (dimIsoProduct S) (rankIsoProduct S)
  obtain ⟨E,hE,hs⟩ := split S
  exact ⟨S,hb,ha,hi,E,hE,hb ▸ hs⟩

end
end PaperIIClean.Manuscript.ToricFactor.Focus34
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.local_residue_map_commutes
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.geometric_rank_argument
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.lemma34_geometric_relative


/-! Final correspondence refinement of #34. SGA 7 I IX 2.1.5,
2.1.10, 2.2.6--7, 3.3, 3.6; Mumford Abelian Varieties §19;
Stacks 04GK (finite etale lifts over henselian local rings).
The exactness and torus conditions are on the actual geometric groups.
All imported geometric results remain explicit typed hypotheses. -/
namespace PaperIIClean.Manuscript.ToricFactor.Focus34
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped ValuativeRel
noncomputable section
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 2048

/-- Splitting is invariant under isomorphism of commutative group
schemes, including multiplication and naturality on all test schemes. -/
theorem splitCoordinates_of_groupIso {k : Type u} [Field k]
    {n : ℕ} {G H : GroupOverRing k} (e : G ≅ H)
    (h : splitCoordinates n G) : splitCoordinates n H := by
  obtain ⟨a,ha⟩ := h
  let b : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ H.X) ≃* (T ⟶ G.X) := fun T =>
    { toFun := fun g => g ≫ (CommGrp.forget _).map e.inv
      invFun := fun g => g ≫ (CommGrp.forget _).map e.hom
      left_inv := by
        intro g
        let F := CommGrp.forget (Over (Spec (CommRingCat.of k)))
        have hi : F.map e.inv ≫ F.map e.hom = 𝟙 H.X :=
          (F.mapIso e).inv_hom_id
        change (g ≫ F.map e.inv) ≫ F.map e.hom = g
        have h₁ : (g ≫ F.map e.inv) ≫ F.map e.hom =
            g ≫ (F.map e.inv ≫ F.map e.hom) :=
          Category.assoc g (F.map e.inv) (F.map e.hom)
        have h₂ : g ≫ (F.map e.inv ≫ F.map e.hom) = g ≫ 𝟙 H.X :=
          congrArg (fun z : H.X ⟶ H.X => g ≫ z) hi
        have h₃ : g ≫ 𝟙 H.X = g := Category.comp_id g
        exact Eq.trans h₁ (Eq.trans h₂ h₃)
      right_inv := by
        intro g
        let F := CommGrp.forget (Over (Spec (CommRingCat.of k)))
        have hi : F.map e.hom ≫ F.map e.inv = 𝟙 G.X :=
          (F.mapIso e).hom_inv_id
        change (g ≫ F.map e.hom) ≫ F.map e.inv = g
        have h₁ : (g ≫ F.map e.hom) ≫ F.map e.inv =
            g ≫ (F.map e.hom ≫ F.map e.inv) :=
          Category.assoc g (F.map e.hom) (F.map e.inv)
        have h₂ : g ≫ (F.map e.hom ≫ F.map e.inv) = g ≫ 𝟙 G.X :=
          congrArg (fun z : G.X ⟶ G.X => g ≫ z) hi
        have h₃ : g ≫ 𝟙 G.X = g := Category.comp_id g
        exact Eq.trans h₁ (Eq.trans h₂ h₃)
      map_mul' := by
        intro x y
        change (x*y) ≫ e.inv.hom.hom.hom =
          (x ≫ e.inv.hom.hom.hom)*(y ≫ e.inv.hom.hom.hom)
        exact MonObj.mul_comp _ _ _ }
  refine ⟨fun T => (b T).trans (a T),?_⟩
  intro T U f g i
  change a T ((f ≫ g) ≫ (CommGrp.forget _).map e.inv) i =
    Units.map f.left.appTop.hom.toMonoidHom
      (a U (g ≫ (CommGrp.forget _).map e.inv) i)
  exact (congrArg (fun z : T ⟶ G.X => a T z i)
    (Category.assoc f g ((CommGrp.forget _).map e.inv))).trans
    (ha T U f (g ≫ (CommGrp.forget _).map e.inv) i)

/-- Finite splitting is an intrinsic condition on the torus, not on B
or on the toric rank equality. It is supplied by the standard torus
character classification over a field. -/
def FiniteResidueSplit {k : Type u} [Field k] (n : ℕ)
    (G : GroupOverRing k) : Prop :=
  ∃ F : FiniteExtension k,
    splitCoordinates n ((groupBaseChange (algebraMap k F.fieldType)).obj G)

variable {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The semistable sequence is exact as a sequence of group schemes:
the torus is the fibre over the unit, with the quotient smooth and
surjective. The torus is split after a finite residue extension. -/
structure SemiabelianExact {A : AbelianVarietyData K}
    (R : GeometricReduction A) : Prop where
  smoothQuotient : Smooth R.quotient.hom.hom.hom.left
  kernel : IsPullback
    ((CommGrp.forget _).map R.torusInclusion)
    (toUnit R.torus.X)
    ((CommGrp.forget _).map R.quotient)
    (η[R.abelianQuotient.G.X])
  torusSplit : FiniteResidueSplit R.toricRank R.torus

/-- From the actual kernel square and the zero-dimensional abelian
quotient's unit isomorphism, the torus inclusion is an isomorphism
of underlying schemes over the residue field. This is not a new
geometric rank assumption. -/
theorem exact_kernel_iso_of_unit_iso {A : AbelianVarietyData K}
    {R : GeometricReduction A} (h : SemiabelianExact R)
    (hunit : IsIso (η[R.abelianQuotient.G.X])) :
    IsIso ((CommGrp.forget _).map R.torusInclusion) :=
  h.kernel.isIso_fst_of_isIso hunit

/-- The further finite unramified extension comes with the actual
abelian variety base change and its Neron identity-component
base-change isomorphism (SGA 7 IX 3.3). -/
structure FurtherNeronStage {A : AbelianVarietyData K}
    (R : GeometricReduction A) where
  extension : LocalExtension K
  unramified : unramifiedIntegers extension
  Aext : AbelianVarietyData extension.ext.fieldType
  baseIso : (groupBaseChange (algebraMap K extension.ext.fieldType)).obj A.G ≅ Aext.G
  reduction : GeometricReduction Aext
  identityIso :
    (groupBaseChange (localResidueMap extension)).obj R.identity.component ≅
      reduction.identity.component

/-- Final manuscript-shaped conclusion, with the actual further
base-changed Neron identity component split. The semistable exact
sequence, finite splitting/lifting, dimension and rank comparison
are separate, named external inputs, not an assumption that B has
the claimed reduction. -/
theorem lemma34_exact_relative {J B : AbelianVarietyData K}
    (RJ : GeometricReduction J) (hJ : RJ.toricRank = J.dim)
    (hsub : IsAbelianSubquotient J B)
    (common : IsAbelianSubquotient J B → Nonempty (GeometricCommonStage J B))
    (preserve : ∀ S : GeometricCommonStage J B,
      RJ.toricRank = J.dim → S.redJ.toricRank = S.Jext.dim)
    (dimIsoProduct : ∀ S : GeometricCommonStage J B,
      S.Jext.dim = S.Bext.dim + S.Cext.dim)
    (rankIsoProduct : ∀ S : GeometricCommonStage J B,
      S.redJ.toricRank = S.redB.toricRank + S.redC.toricRank)
    (exactSeq : ∀ S : GeometricCommonStage J B, SemiabelianExact S.redB)
    (zeroDimUnit : ∀ S : GeometricCommonStage J B,
      S.redB.abelianQuotient.dim = 0 →
        IsIso (η[S.redB.abelianQuotient.G.X]))
    (liftSplit : ∀ S : GeometricCommonStage J B,
      FiniteResidueSplit S.redB.toricRank S.redB.torus →
      ∃ E : FurtherNeronStage S.redB,
        splitCoordinates S.redB.toricRank
          ((groupBaseChange (localResidueMap E.extension)).obj S.redB.torus)) :
    ∃ S : GeometricCommonStage J B,
      S.redB.toricRank = B.dim ∧ S.redB.abelianQuotient.dim = 0 ∧
      IsIso ((CommGrp.forget _).map S.redB.torusInclusion) ∧
      IsIso S.redB.torusInclusion ∧
      ∃ E : FurtherNeronStage S.redB,
        splitCoordinates B.dim E.reduction.identity.component := by
  obtain ⟨S⟩ := common hsub
  obtain ⟨hb,ha,hi⟩ := geometric_rank_argument S (preserve S hJ)
    (dimIsoProduct S) (rankIsoProduct S)
  have hExact := exactSeq S
  have hUnderlying := exact_kernel_iso_of_unit_iso hExact (zeroDimUnit S ha)
  obtain ⟨E,hs⟩ := liftSplit S hExact.torusSplit
  letI : IsIso S.redB.torusInclusion := hi
  let e : (groupBaseChange (localResidueMap E.extension)).obj S.redB.torus ≅
      E.reduction.identity.component :=
    (groupBaseChange (localResidueMap E.extension)).mapIso
      (asIso S.redB.torusInclusion) ≪≫ E.identityIso
  have hs' := splitCoordinates_of_groupIso e hs
  exact ⟨S,hb,ha,hUnderlying,hi,E,hb ▸ hs'⟩

end
end PaperIIClean.Manuscript.ToricFactor.Focus34
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.splitCoordinates_of_groupIso
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.exact_kernel_iso_of_unit_iso
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.lemma34_exact_relative


/-! Manuscript #34: independent literature interfaces and actual
applications. Do not confuse the relative certificate candidate below
with formal proofs of the cited general geometric theorems. -/
namespace PaperIIClean.Manuscript.ToricFactor.Focus34
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped ValuativeRel
noncomputable section
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 2048

variable {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Poincare reducibility is used before any reduction hypothesis on B.
The product is specified by group projections and a binary fan. -/
structure PoincareComplement (J B : AbelianVarietyData K) where
  C : AbelianVarietyData K
  productGroup : GroupOverRing K
  fst : productGroup ⟶ B.G
  snd : productGroup ⟶ C.G
  productLimit : IsLimit (BinaryFan.mk
    ((CommGrp.forget _).map fst) ((CommGrp.forget _).map snd))
  isogeny : productGroup ⟶ J.G
  finiteIsogeny : IsFinite isogeny.hom.hom.hom.left
  surjIsogeny : AlgebraicGeometry.Surjective isogeny.hom.hom.hom.left

/-- The common semistable stage is tied to the previously obtained
complement and isogeny, not a new unrelated complementary factor.
Base change compatibility is explicit in all three diagrams. -/
structure ComplementSemistableStage {J B : AbelianVarietyData K}
    (P : PoincareComplement J B) where
  stage : GeometricCommonStage J B
  Cbase : (groupBaseChange (algebraMap K stage.extension.ext.fieldType)).obj P.C.G ≅
    stage.Cext.G
  productBase :
    (groupBaseChange (algebraMap K stage.extension.ext.fieldType)).obj P.productGroup ≅
      stage.productGroup
  fstComm :
    (groupBaseChange (algebraMap K stage.extension.ext.fieldType)).map P.fst ≫ stage.Bbase.hom =
      productBase.hom ≫ stage.productFst
  sndComm :
    (groupBaseChange (algebraMap K stage.extension.ext.fieldType)).map P.snd ≫ Cbase.hom =
      productBase.hom ≫ stage.productSnd
  isogenyComm :
    (groupBaseChange (algebraMap K stage.extension.ext.fieldType)).map P.isogeny ≫ stage.Jbase.hom =
      productBase.hom ≫ stage.isogeny
  exactJ : SemiabelianExact stage.redJ
  exactB : SemiabelianExact stage.redB
  exactC : SemiabelianExact stage.redC

/-- A finite etale lift of the *specified* residue extension. This
does not refer to any torus or abelian variety. The residue-field
identification is over the original residue field. -/
structure ResidueExtensionLift (F : FiniteExtension 𝓀[K]) where
  extension : LocalExtension K
  unramified : unramifiedIntegers extension
  residueIso : F.fieldType ≃+* 𝓀[extension.ext.fieldType]
  residueComm :
    residueIso.toRingHom.comp (algebraMap 𝓀[K] F.fieldType) = localResidueMap extension

/-- The semistable identity component after a specified finite
extension. No splitting of a torus is required as an input here. -/
structure IdentityBaseChangeData {A : AbelianVarietyData K}
    (R : GeometricReduction A) (E : LocalExtension K) where
  Aext : AbelianVarietyData E.ext.fieldType
  baseIso : (groupBaseChange (algebraMap K E.ext.fieldType)).obj A.G ≅ Aext.G
  reduction : GeometricReduction Aext
  exactReduction : SemiabelianExact reduction
  identityIso :
    (groupBaseChange (localResidueMap E)).obj R.identity.component ≅
      reduction.identity.component

/-- Composition of genuine group-scheme base-change functors,
obtained from the pullback-composition comparison in Mathlib. -/
def groupBaseChangeCompIso {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    groupBaseChange (g.comp f) ≅ groupBaseChange f ⋙ groupBaseChange g := by
  unfold groupBaseChange
  change (Over.pullback (Spec.map (CommRingCat.ofHom f ≫ CommRingCat.ofHom g))).mapCommGrp ≅ _
  rw [Spec.map_comp]
  exact (Functor.mapCommGrpNatIso (Over.pullbackComp
    (Spec.map (CommRingCat.ofHom g)) (Spec.map (CommRingCat.ofHom f)))) ≪≫
    Functor.mapCommGrpCompIso

/-- Exactness gives the group-scheme isomorphism, not merely a
numerical rank or an isomorphism of underlying spaces. -/
def torusGroupIsoOfUnitIso {A : AbelianVarietyData K}
    {R : GeometricReduction A} (h : SemiabelianExact R)
    (hu : IsIso (η[R.abelianQuotient.G.X])) :
    R.torus ≅ R.identity.component := by
  letI : IsIso R.torusInclusion.hom.hom.hom :=
    exact_kernel_iso_of_unit_iso h hu
  let e : R.torus.X ≅ R.identity.component.X :=
    asIso R.torusInclusion.hom.hom.hom
  letI : IsMonHom e.hom := by
    change IsMonHom R.torusInclusion.hom.hom.hom
    infer_instance
  exact CommGrp.mkIso' (G := R.torus.X) (H := R.identity.component.X) e

/-- Literature statements, not axioms or declarations with admissions.
Each field is a universal explicit proposition. No field states
Lemma #34, nor asserts that a subquotient of a totally toric variety
has totally toric reduction. Semistability, rank comparison,
zero-dimensional abelian variety, etale lifting, and split-torus
base change have independent mathematical scopes. -/
structure Lemma34LiteratureInputs : Prop where
  poincare :
    ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] (J B : AbelianVarietyData L),
      IsAbelianSubquotient J B → Nonempty (PoincareComplement J B)
  commonSemistability :
    ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] {J B : AbelianVarietyData L}
      (P : PoincareComplement J B) (RJ : GeometricReduction J),
      SemiabelianExact RJ → Nonempty (ComplementSemistableStage P)
  rankStable :
    ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] {A : AbelianVarietyData L}
      (R : GeometricReduction A) (E : LocalExtension L)
      (Aext : AbelianVarietyData E.ext.fieldType)
      (Rext : GeometricReduction Aext),
      ((groupBaseChange (algebraMap L E.ext.fieldType)).obj A.G ≅ Aext.G) →
      SemiabelianExact R → SemiabelianExact Rext →
      Rext.toricRank = R.toricRank
  dimIsoProduct :
    ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] {J B : AbelianVarietyData L}
      (S : GeometricCommonStage J B),
      S.Jext.dim = S.Bext.dim + S.Cext.dim
  rankIsoProduct :
    ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] {J B : AbelianVarietyData L}
      (S : GeometricCommonStage J B),
      SemiabelianExact S.redJ → SemiabelianExact S.redB → SemiabelianExact S.redC →
      S.redJ.toricRank = S.redB.toricRank + S.redC.toricRank
  zeroDimUnit :
    ∀ (k : Type u) [Field k] (A : AbelianVarietyData k),
      A.dim = 0 → IsIso (η[A.G.X])
  liftResidue :
    ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] (F : FiniteExtension 𝓀[L]),
      Nonempty (ResidueExtensionLift (K := L) F)
  splitBaseChange :
    ∀ (k k' : Type u) [Field k] [Field k'] (f : k →+* k')
      (n : ℕ) (G : GroupOverRing k),
      splitCoordinates n G → splitCoordinates n ((groupBaseChange f).obj G)
  identityBaseChange :
    ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] {A : AbelianVarietyData L}
      (R : GeometricReduction A) (E : LocalExtension L),
      SemiabelianExact R → Nonempty (IdentityBaseChangeData R E)

/-- Apply residue lifting to the actual splitting field furnished
by the torus, then transport the split coordinates along the
residue-field isomorphism. This removes the earlier packaged
hypothesis that a splitting extension of the specific torus exists. -/
theorem split_after_actual_residue_lift (H : Lemma34LiteratureInputs.{u})
    {n : ℕ} {T : GroupOverRing 𝓀[K]} (hs : FiniteResidueSplit n T) :
    ∃ E : LocalExtension K, unramifiedIntegers E ∧
      splitCoordinates n ((groupBaseChange (localResidueMap E)).obj T) := by
  obtain ⟨F,hF⟩ := hs
  obtain ⟨D⟩ := H.liftResidue K F
  have h := H.splitBaseChange F.fieldType 𝓀[D.extension.ext.fieldType]
    D.residueIso.toRingHom n ((groupBaseChange (algebraMap 𝓀[K] F.fieldType)).obj T) hF
  let e := (groupBaseChangeCompIso (algebraMap 𝓀[K] F.fieldType)
    D.residueIso.toRingHom).app T
  have h' := splitCoordinates_of_groupIso e.symm h
  rw [D.residueComm] at h'
  exact ⟨D.extension,D.unramified,h'⟩

/-- Manuscript lemma #34, lines 2589--2617, relative to the
independent general geometric inputs listed above. The isogeny
is obtained first, the semistable extension second, and the
vanishing of the abelian parts is proved, not assumed. The final
split component belongs to the actual further local extension. -/
theorem lemma34_certification_candidate (H : Lemma34LiteratureInputs.{u})
    {J B : AbelianVarietyData K}
    (RJ : GeometricReduction J) (hRJ : SemiabelianExact RJ)
    (hJ : RJ.toricRank = J.dim) (hsub : IsAbelianSubquotient J B) :
    ∃ S : GeometricCommonStage J B,
      SemiabelianExact S.redB ∧
      S.redB.toricRank = B.dim ∧ S.redB.abelianQuotient.dim = 0 ∧
      Nonempty (S.redB.torus ≅ S.redB.identity.component) ∧
      ∃ E : LocalExtension S.extension.ext.fieldType, unramifiedIntegers E ∧
        ∃ D : IdentityBaseChangeData S.redB E,
          splitCoordinates B.dim D.reduction.identity.component := by
  obtain ⟨P⟩ := H.poincare K J B hsub
  obtain ⟨W⟩ := H.commonSemistability K P RJ hRJ
  let S := W.stage
  have ht : S.redJ.toricRank = S.Jext.dim := by
    calc
      S.redJ.toricRank = RJ.toricRank :=
        H.rankStable K RJ S.extension S.Jext S.redJ S.Jbase hRJ W.exactJ
      _ = J.dim := hJ
      _ = S.Jext.dim := S.dimJ.symm
  obtain ⟨hb,_,ha,_⟩ := abelian_parts_vanish
    S.Jext.dim S.Bext.dim S.Cext.dim
    S.redJ.toricRank S.redB.toricRank S.redC.toricRank
    S.redB.abelianQuotient.dim S.redC.abelianQuotient.dim
    (H.dimIsoProduct K S) (H.rankIsoProduct K S W.exactJ W.exactB W.exactC)
    ht S.redB.dimension_sum S.redC.dimension_sum
  let e := torusGroupIsoOfUnitIso W.exactB
    (H.zeroDimUnit 𝓀[S.extension.ext.fieldType] S.redB.abelianQuotient ha)
  obtain ⟨E,hE,hs⟩ := split_after_actual_residue_lift H W.exactB.torusSplit
  obtain ⟨D⟩ := H.identityBaseChange S.extension.ext.fieldType S.redB E W.exactB
  let e' := (groupBaseChange (localResidueMap E)).mapIso e ≪≫ D.identityIso
  have hsplit := splitCoordinates_of_groupIso e' hs
  have hr : S.redB.toricRank = B.dim := hb.trans S.dimB
  exact ⟨S,W.exactB,hr,ha,⟨e⟩,E,hE,D,hr ▸ hsplit⟩

end
end PaperIIClean.Manuscript.ToricFactor.Focus34
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.groupBaseChangeCompIso
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.torusGroupIsoOfUnitIso
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.split_after_actual_residue_lift
#print axioms PaperIIClean.Manuscript.ToricFactor.Focus34.lemma34_certification_candidate
