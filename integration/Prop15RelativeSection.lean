import Prop15JacobianInvariant
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.NormIdealSheaf
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! The quadratic norm on arbitrary opens, including after passage to the
universal parameter scheme of the source Jacobian. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.RigidifiedPicard Stacks.Picard Stacks.SheafOfModules
open Faltings Faltings.relativePicZeroFunctor
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The involutions on rings of sections commute with restriction,
including on the overlaps of two different free charts. -/
theorem quotientSectionInvolution_restrict {X Y : Scheme.{u}}
    (q : X ⟶ Y) (i : X ⟶ X) (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X)
    {U V : Y.Opens} (j : V ⟶ U) (x : Γ(X, q ⁻¹ᵁ U)) :
    X.presheaf.map ((Opens.map q.base).map j).op
        (quotientSectionInvolution q i h hsq U x) =
      quotientSectionInvolution q i h hsq V
        (X.presheaf.map ((Opens.map q.base).map j).op x) := by
  have hv (W : Y.Opens) : q ⁻¹ᵁ W ≤ i ⁻¹ᵁ (q ⁻¹ᵁ W) := by
    intro z hz
    change q (i z) ∈ W
    rw [← Scheme.Hom.comp_apply, h]
    exact hz
  let ρ := ((Opens.map q.base).map j).op
  have eq : i.appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (hv U) ≫ X.presheaf.map ρ =
      X.presheaf.map ρ ≫ i.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (hv V) := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  exact congrArg (fun f : Γ(X, q ⁻¹ᵁ U) ⟶ Γ(X, q ⁻¹ᵁ V) => f x) eq

/-- The determinant norm agrees with the deck product on every open.
At each source point choose a free affine neighbourhood downstairs and
compute the number of basis vectors at the image prime. -/
theorem quadratic_section_norm_of_generic_all {X Y : Scheme.{u}} [IsIntegral X]
    (q : X ⟶ Y) (i : X ⟶ X) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2]
    (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X)
    (hsp : i (genericPoint X) ⤳ genericPoint X)
    (hn : X.presheaf.stalkSpecializes hsp ≫ i.stalkMap (genericPoint X) ≠
      𝟙 X.functionField) (U : Y.Opens) (x : Γ(X, q ⁻¹ᵁ U)) :
    letI := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree q 2
    q.app U (Stacks.Norm.normApp q U x) =
      x * quotientSectionInvolution q i h hsq U x := by
  classical
  letI := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree q 2
  choose V hv vle hfree using fun z : ↥(q ⁻¹ᵁ U) =>
    Stacks.Norm.exists_affineOpens_mem_le_free q (q z.val) U z.property
  refine X.sheaf.eq_of_locally_eq' (fun z : ↥(q ⁻¹ᵁ U) => q ⁻¹ᵁ (V z).val)
    (q ⁻¹ᵁ U) (fun z => (Opens.map q.base).map (homOfLE (vle z)))
    (fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hv ⟨z, hz⟩⟩) _ _ ?_
  intro z
  let W := V z
  let j : W.val ⟶ U := homOfLE (vle z)
  let ρ := ((Opens.map q.base).map j).op
  letI : Nonempty (q ⁻¹ᵁ W.val : X.Opens) := ⟨⟨z.val, hv z⟩⟩
  letI : Nonempty (W.val : Y.Opens) := ⟨⟨q z.val, hv z⟩⟩
  have hV : IsAffineOpen (q ⁻¹ᵁ W.val) := IsAffineHom.isAffine_preimage W.val W.property
  letI := (q.app W.val).hom.toAlgebra
  letI : Module.Free Γ(Y, W.val) Γ(X, q ⁻¹ᵁ W.val) := hfree z
  letI : Module.Finite Γ(Y, W.val) Γ(X, q ⁻¹ᵁ W.val) :=
    (Stacks.Norm.module_finite_and_projective_sections q W).1
  let p := W.property.primeIdealOf ⟨q z.val, hv z⟩
  have hr : Module.finrank Γ(Y, W.val) Γ(X, q ⁻¹ᵁ W.val) = 2 := by
    have e := Stacks.Norm.rankAtStalk_sections q 2 W p
    rw [Module.rankAtStalk_eq_finrank_of_free] at e
    simpa using e
  let b := Module.finBasisOfFinrankEq Γ(Y, W.val) Γ(X, q ⁻¹ᵁ W.val) hr
  have he := congr($(q.naturality j.op) (Stacks.Norm.normApp q U x))
  simp only [ConcreteCategory.comp_apply] at he
  change q.app W.val (Y.presheaf.map j.op (Stacks.Norm.normApp q U x)) =
    X.presheaf.map ρ (q.app U (Stacks.Norm.normApp q U x)) at he
  change X.presheaf.map ρ (q.app U (Stacks.Norm.normApp q U x)) =
    X.presheaf.map ρ (x * quotientSectionInvolution q i h hsq U x)
  rw [← he, ← Stacks.Norm.normApp_naturality q j x, map_mul,
    quotientSectionInvolution_restrict q i h hsq j x]
  exact quadratic_section_norm_of_generic_action q i h hsq W hV hsp hn b _

/-- Injectivity of the function field map for a dominant projection
detects nontriviality of the lifted action. -/
theorem generic_action_moved_of_dominant {A B : Scheme.{u}}
    [IsIntegral A] [IsIntegral B] (j : A ⟶ A) (i : B ⟶ B) (p : A ⟶ B)
    [IsDominant j] [IsDominant i] [IsDominant p] (he : j ≫ p = p ≫ i)
    (hi : i (genericPoint B) ⤳ genericPoint B)
    (hn : B.presheaf.stalkSpecializes hi ≫ i.stalkMap (genericPoint B) ≠
      𝟙 B.functionField)
    (hj : j (genericPoint A) ⤳ genericPoint A) :
    A.presheaf.stalkSpecializes hj ≫ j.stalkMap (genericPoint A) ≠
      𝟙 A.functionField := by
  intro h
  have hj' : dominantFunctionFieldMap j = RingHom.id A.functionField := by
    rw [← functionFieldMap_eq_dominantFunctionFieldMap j]
    exact congrArg CommRingCat.Hom.hom h
  have same : ∀ (a b : A ⟶ B) [IsDominant a] [IsDominant b], a = b →
      dominantFunctionFieldMap a = dominantFunctionFieldMap b := by
    intro a b ha hb e
    subst b
    rfl
  have cmp := same (j ≫ p) (p ≫ i) he
  rw [Stacks.Chow.dominantFunctionFieldMap_comp,
    Stacks.Chow.dominantFunctionFieldMap_comp, hj'] at cmp
  have ei : dominantFunctionFieldMap i = RingHom.id B.functionField := by
    apply RingHom.ext
    intro y
    apply (dominantFunctionFieldMap p).injective
    exact (DFunLike.congr_fun cmp y).symm
  rw [← functionFieldMap_eq_dominantFunctionFieldMap i] at ei
  apply hn
  exact CommRingCat.hom_ext ei

/-- On the source curve times its Jacobian the projection is dominant.
Geometric integrality and smoothness make this an integral test scheme.
Thus no new hypothesis on its generic point or on a system of bases
is needed to apply the norm calculation to the universal line bundle. -/
theorem quadratic_section_norm_on_jacobian
    {L : Type u} [Field L] [CharZero L] {X Y : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of L)) (sY : Y ⟶ Spec (.of L))
    [IsSmoothProjectiveCurve L sX] [IsSmoothProjectiveCurve L sY]
    (q : X ⟶ Y) (hq : q ≫ sY = sX)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q 2]
    (i : X ⟶ X) (hi : i ≫ sX = sX)
    (h : i ≫ q = q) (hsq : i ≫ i = 𝟙 X)
    (hsp : i (genericPoint X) ⤳ genericPoint X)
    (hn : X.presheaf.stalkSpecializes hsp ≫ i.stalkMap (genericPoint X) ≠
      𝟙 X.functionField) (JX : Jacobian L sX) :
    let f := overCurveMap sX sY q hq JX.J
    let j := overCurveMap sX sX i hi JX.J
    letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2 :=
      curve_baseChange_rank sX sY q hq JX.J.hom 2
    letI := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f 2
    ∃ (hf : j ≫ f = f) (hj : j ≫ j = 𝟙 _),
      ∀ (U : (bc sY JX.J).Opens) (x : Γ(bc sX JX.J, f ⁻¹ᵁ U)),
        f.app U (Stacks.Norm.normApp f U x) =
          x * quotientSectionInvolution f j hf hj U x := by
  let f := overCurveMap sX sY q hq JX.J
  let j := overCurveMap sX sX i hi JX.J
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2 :=
    curve_baseChange_rank sX sY q hq JX.J.hom 2
  letI := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f 2
  have hf : j ≫ f = f := overCurveMap_fixed sX sY q hq i hi h JX.J
  have hj : j ≫ j = 𝟙 _ := by
    apply pullback.hom_ext
    · change (overCurveMap sX sX i hi JX.J ≫ overCurveMap sX sX i hi JX.J) ≫
          pullback.fst sX JX.J.hom = (𝟙 _) ≫ pullback.fst sX JX.J.hom
      rw [Category.assoc, overCurveMap_fst, ← Category.assoc, overCurveMap_fst,
          Category.assoc, hsq, Category.comp_id, Category.id_comp]
    · change (overCurveMap sX sX i hi JX.J ≫ overCurveMap sX sX i hi JX.J) ≫
          bcProj sX JX.J = (𝟙 _) ≫ bcProj sX JX.J
      simp only [Category.assoc, overCurveMap_snd, Category.id_comp]
  letI := JX.grpObj
  letI := JX.isAbelianVariety
  letI : IsLocallyNoetherian (Spec (.of L)) := isLocallyNoetherian_Spec.mpr inferInstance
  letI : IsLocallyNoetherian JX.J.left := LocallyOfFiniteType.isLocallyNoetherian JX.J.hom
  letI : IsIntegral JX.J.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (f := JX.J.hom)
  letI : Smooth sX := SmoothOfRelativeDimension.smooth 1 sX
  letI : IsIntegral (bc sX JX.J) := by
    change IsIntegral (pullback sX JX.J.hom)
    infer_instance
  letI : IsIso i := ⟨⟨i, hsq, hsq⟩⟩
  letI : IsIso j := ⟨⟨j, hj, hj⟩⟩
  have hjsp : j (genericPoint (bc sX JX.J)) ⤳ genericPoint (bc sX JX.J) := by
    rw [map_genericPoint_of_isDominant j]
  have hn' := generic_action_moved_of_dominant j i (pullback.fst sX JX.J.hom)
    (overCurveMap_fst sX sX i hi JX.J) hsp hn hjsp
  exact ⟨hf, hj, quadratic_section_norm_of_generic_all f j hf hj hjsp hn'⟩

end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.quotientSectionInvolution_restrict
#print axioms PaperIIExternal.RelativeNorm.quadratic_section_norm_of_generic_all
#print axioms PaperIIExternal.RelativeNorm.generic_action_moved_of_dominant
#print axioms PaperIIExternal.RelativeNorm.quadratic_section_norm_on_jacobian
