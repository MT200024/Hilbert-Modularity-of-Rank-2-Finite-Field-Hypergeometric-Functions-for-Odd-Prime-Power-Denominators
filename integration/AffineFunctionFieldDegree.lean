import Mathlib.LinearAlgebra.Dimension.Localization
import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Curves.SeparableClosedPoint

/-! Proposition #15: transport the verified actual affine degree to the
actual scheme morphism, then specialize the determinant norm. Neither
a prescribed rank nor a function-field comparison is assumed. -/
open AlgebraicGeometry CategoryTheory Polynomial
namespace PaperIIExternal.ActualRank
noncomputable section
universe u

/-- Proof-irrelevant transport of the actual function-field map along
an equality of dominant morphisms. -/
private theorem dominant_map_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f g : X ⟶ Y) [IsDominant f] [IsDominant g] (h : f = g) :
    dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
  subst g
  rfl

set_option maxHeartbeats 30000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affine_generic_germ_natural {R S : CommRingCat.{u}}
    [IsDomain R] [IsDomain S] (f : R ⟶ S) [IsDominant (Spec.map f)] (x : R) :
    dominantFunctionFieldMap (Spec.map f) (algebraMap R (Spec R).functionField x) =
      algebraMap S (Spec S).functionField (f x) := by
  letI : Nonempty (⊤ : (Spec R).Opens) := ⟨⟨genericPoint (Spec R), trivial⟩⟩
  letI : Nonempty (⊤ : (Spec S).Opens) := ⟨⟨genericPoint (Spec S), trivial⟩⟩
  have hn : (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) =
      (Scheme.ΓSpecIso S).inv (f x) := by
    simpa only [CommRingCat.comp_apply] using
      congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => m x)
        (Scheme.ΓSpecIso_inv_naturality f).symm
  change dominantFunctionFieldMap (Spec.map f)
    ((Spec R).germToFunctionField ⊤ ((Scheme.ΓSpecIso R).inv x)) =
      (Spec S).germToFunctionField ⊤ ((Scheme.ΓSpecIso S).inv (f x))
  rw [dominantFunctionFieldMap_germToFunctionField_of_mem (Spec.map f)
    (genericPoint (Spec S)) ⊤ trivial ⊤ trivial le_top]
  congr 1

set_option maxHeartbeats 40000000 in
set_option backward.isDefEq.respectTransparency false in
theorem affine_function_field_degree {R S : CommRingCat.{u}}
    [IsDomain R] [IsDomain S] (f : R ⟶ S) (hf : Function.Injective f.hom)
    [IsDominant (Spec.map f)] :
    letI : Algebra R S := f.hom.toAlgebra
    letI : Algebra (Spec R).functionField (Spec S).functionField :=
      (dominantFunctionFieldMap (Spec.map f)).toAlgebra
    Module.finrank (Spec R).functionField (Spec S).functionField =
      Module.finrank R S := by
  letI : Algebra R S := f.hom.toAlgebra
  letI : Algebra (Spec R).functionField (Spec S).functionField :=
    (dominantFunctionFieldMap (Spec.map f)).toAlgebra
  letI : Algebra R (Spec R).functionField := inferInstance
  letI : Algebra S (Spec S).functionField := inferInstance
  letI : IsFractionRing R (Spec R).functionField := functionField_isFractionRing_of_affine R
  letI : IsFractionRing S (Spec S).functionField := functionField_isFractionRing_of_affine S
  letI : Algebra R (Spec S).functionField :=
    ((algebraMap S (Spec S).functionField).comp f.hom).toAlgebra
  letI : IsScalarTower R S (Spec S).functionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower R (Spec R).functionField (Spec S).functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap S (Spec S).functionField (f x) =
      dominantFunctionFieldMap (Spec.map f) (algebraMap R (Spec R).functionField x)
    exact (affine_generic_germ_natural f x).symm
  exact IsFractionRing.finrank_eq R (Spec R).functionField S (Spec S).functionField


set_option maxHeartbeats 8000000 in
/-- The function-field extension of a dominant chart is compatible with
the actual global morphism. This proof is generic in the schemes, so
elaboration does not unfold the glued curve or quadratic coordinate rings. -/
theorem chart_function_field_finrank {U V X Y : Scheme.{u}}
    [IsIntegral U] [IsIntegral V] [IsIntegral X] [IsIntegral Y]
    (a : U ⟶ V) (q : X ⟶ Y) (i : U ⟶ X) (j : V ⟶ Y)
    [IsDominant a] [IsDominant q] [IsDominant i] [IsDominant j]
    [IsOpenImmersion i] [IsOpenImmersion j] (hsq : i ≫ q = a ≫ j) :
    letI : Algebra Y.functionField X.functionField :=
      (dominantFunctionFieldMap q).toAlgebra
    letI : Algebra V.functionField U.functionField :=
      (dominantFunctionFieldMap a).toAlgebra
    Module.finrank Y.functionField X.functionField =
      Module.finrank V.functionField U.functionField := by
  letI : Algebra Y.functionField X.functionField := (dominantFunctionFieldMap q).toAlgebra
  letI : Algebra V.functionField U.functionField := (dominantFunctionFieldMap a).toAlgebra
  let eX := Stacks.Chow.functionFieldEquiv_openImmersion i
  let eY := Stacks.Chow.functionFieldEquiv_openImmersion j
  have hc : (dominantFunctionFieldMap a).comp eY.toRingHom =
      eX.toRingHom.comp (dominantFunctionFieldMap q) := by
    change (dominantFunctionFieldMap a).comp (dominantFunctionFieldMap j) =
      (dominantFunctionFieldMap i).comp (dominantFunctionFieldMap q)
    calc
      _ = dominantFunctionFieldMap (a ≫ j) :=
        (Stacks.Chow.dominantFunctionFieldMap_comp a j).symm
      _ = dominantFunctionFieldMap (i ≫ q) :=
        dominant_map_congr _ _ hsq.symm
      _ = _ := Stacks.Chow.dominantFunctionFieldMap_comp i q
  exact Algebra.finrank_eq_of_equiv_equiv eY eX hc

set_option maxHeartbeats 8000000 in
/-- A rank computation on the actual affine chart determines the global
rank of the morphism of proper integral curves. -/
theorem global_rank_of_chart_finrank {K : Type u} [Field K]
    {U V X Y : Scheme.{u}}
    [IsIntegral U] [IsIntegral V] [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    [IsCurve K sX] [IsCurve K sY] [IsProper sX] [IsProper sY] [IsNormal Y]
    (a : U ⟶ V) (q : X ⟶ Y) (i : U ⟶ X) (j : V ⟶ Y)
    [IsDominant a] [IsDominant i] [IsDominant j]
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hq : q ≫ sY = sX) (hnc : ¬ ∃ y : Y, ∀ x : X, q.base x = y)
    (hsq : i ≫ q = a ≫ j) (d : ℕ)
    (ha : letI : Algebra V.functionField U.functionField :=
      (dominantFunctionFieldMap a).toAlgebra
      Module.finrank V.functionField U.functionField = d) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d := by
  letI : LocallyOfFiniteType q := locallyOfFiniteType_of_isCurve_comp K sX sY q hq
  letI : IsDominant q := isDominant_of_not_constant K sX sY q hnc
  letI : Algebra Y.functionField X.functionField := (dominantFunctionFieldMap q).toAlgebra
  have hdegree : degreeOver q = d := by
    rw [degreeOver_eq_finrank q (by rfl)]
    exact (chart_function_field_finrank a q i j hsq).trans ha
  have hrank := isFiniteLocallyFreeOfRank_degreeOver_of_not_constant sX sY q hq hnc
  change Stacks.Morphisms.IsFiniteLocallyFreeOfRank q (degreeOver q) at hrank
  rw [hdegree] at hrank
  exact hrank


set_option maxHeartbeats 4000000 in
/-- A positive coordinate-ring rank forces the actual affine map to be
dominant. Work with abstract bundled rings, not unfolded Dickson algebras. -/
theorem spec_map_dominant_of_positive_rank {R S : CommRingCat.{u}}
    [IsDomain R] [IsDomain S] (f : R ⟶ S) (d : ℕ) (hd : 0 < d)
    (hr : letI : Algebra R S := f.hom.toAlgebra
      Module.finrank R S = d) :
    IsDominant (Spec.map f) := by
  letI : Algebra R S := f.hom.toAlgebra
  have hfaith : FaithfulSMul R S := by
    by_contra hn
    have hz := Module.finrank_eq_zero_of_not_faithfulSMul hn
    omega
  letI : FaithfulSMul R S := hfaith
  have hinj : Function.Injective f.hom := FaithfulSMul.algebraMap_injective R S
  apply ((tfae_isDominant_of_isIntegral (Spec.map f)).out 1 2).mpr
  rw [genericPoint_eq_bot_of_affine,genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  change Ideal.comap f.hom ⊥ = ⊥
  apply Ideal.ext
  intro x
  change f.hom x ∈ (⊥ : Ideal S) ↔ x ∈ (⊥ : Ideal R)
  simp only [Ideal.mem_bot]
  constructor
  · intro hx
    apply hinj
    rw [hx,map_zero]
  · intro hx
    rw [hx,map_zero]

set_option maxHeartbeats 4000000 in
/-- The scheme function-field rank inherits the already proved positive
coordinate-ring rank, with the same morphism-induced algebra structure. -/
theorem spec_map_finrank_of_positive_rank {R S : CommRingCat.{u}}
    [IsDomain R] [IsDomain S] (f : R ⟶ S) (d : ℕ) (hd : 0 < d)
    (hr : letI : Algebra R S := f.hom.toAlgebra
      Module.finrank R S = d) :
    letI : IsDominant (Spec.map f) := spec_map_dominant_of_positive_rank f d hd hr
    letI : Algebra (Spec R).functionField (Spec S).functionField :=
      (dominantFunctionFieldMap (Spec.map f)).toAlgebra
    Module.finrank (Spec R).functionField (Spec S).functionField = d := by
  letI : IsDominant (Spec.map f) := spec_map_dominant_of_positive_rank f d hd hr
  letI : Algebra (Spec R).functionField (Spec S).functionField :=
    (dominantFunctionFieldMap (Spec.map f)).toAlgebra
  letI : Algebra R S := f.hom.toAlgebra
  have hfaith : FaithfulSMul R S := by
    by_contra hn
    have hz := Module.finrank_eq_zero_of_not_faithfulSMul hn
    omega
  letI : FaithfulSMul R S := hfaith
  have hinj : Function.Injective f.hom := FaithfulSMul.algebraMap_injective R S
  exact (affine_function_field_degree f hinj).trans hr


/-- The actual affine function-field rank, using the dominant map induced
by the specified ring homomorphism. This is a proposition, not an assumed
instance or a replacement rank invariant. Keeping its head opaque during
elaboration prevents concrete coordinate-ring and stalk computations. -/
@[irreducible] def AffineFunctionFieldRank {R S : CommRingCat.{u}}
    [IsDomain R] [IsDomain S] (f : R ⟶ S) (d : ℕ) : Prop :=
  ∃ h : IsDominant (Spec.map f),
    letI : IsDominant (Spec.map f) := h
    letI : Algebra (Spec R).functionField (Spec S).functionField :=
      (dominantFunctionFieldMap (Spec.map f)).toAlgebra
    Module.finrank (Spec R).functionField (Spec S).functionField = d

set_option maxHeartbeats 4000000 in
theorem spec_map_has_function_field_rank {R S : CommRingCat.{u}}
    [IsDomain R] [IsDomain S] (f : R ⟶ S) (d : ℕ) (hd : 0 < d)
    (hr : letI : Algebra R S := f.hom.toAlgebra
      Module.finrank R S = d) :
    AffineFunctionFieldRank f d := by
  unfold AffineFunctionFieldRank
  exact ⟨spec_map_dominant_of_positive_rank f d hd hr,
    spec_map_finrank_of_positive_rank f d hd hr⟩

set_option maxHeartbeats 4000000 in
/-- Transport a proved rank of a specified affine chart to the actual
global finite locally free rank, unpacking the same dominance witness
and the morphism-induced algebra only in the abstract setting. -/
theorem global_rank_of_spec_chart_rank {K : Type u} [Field K]
    {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    [IsCurve K sX] [IsCurve K sY] [IsProper sX] [IsProper sY] [IsNormal Y]
    (f : R ⟶ S) (q : X ⟶ Y)
    (i : Spec S ⟶ X) (j : Spec R ⟶ Y)
    [IsDominant i] [IsDominant j] [IsOpenImmersion i] [IsOpenImmersion j]
    (hq : q ≫ sY = sX) (hnc : ¬ ∃ y : Y, ∀ x : X, q.base x = y)
    (hsq : i ≫ q = Spec.map f ≫ j) (d : ℕ)
    (hr : AffineFunctionFieldRank f d) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d := by
  unfold AffineFunctionFieldRank at hr
  obtain ⟨hdom,hrank⟩ := hr
  letI : IsDominant (Spec.map f) := hdom
  exact global_rank_of_chart_finrank sX sY (Spec.map f) q i j hq hnc hsq d hrank

end
end PaperIIExternal.ActualRank
#print axioms PaperIIExternal.ActualRank.affine_function_field_degree
#print axioms PaperIIExternal.ActualRank.chart_function_field_finrank
#print axioms PaperIIExternal.ActualRank.global_rank_of_chart_finrank

#print axioms PaperIIExternal.ActualRank.spec_map_dominant_of_positive_rank
#print axioms PaperIIExternal.ActualRank.spec_map_finrank_of_positive_rank

#print axioms PaperIIExternal.ActualRank.AffineFunctionFieldRank
#print axioms PaperIIExternal.ActualRank.spec_map_has_function_field_rank
#print axioms PaperIIExternal.ActualRank.global_rank_of_spec_chart_rank
