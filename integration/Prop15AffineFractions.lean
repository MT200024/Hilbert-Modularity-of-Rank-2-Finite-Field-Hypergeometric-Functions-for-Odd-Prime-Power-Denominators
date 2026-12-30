import DicksonAffineFaithful
import Prop15Fractions
namespace PaperIIExternal.QuotientCoordinates
set_option maxHeartbeats 6000000
open Polynomial PaperIIClean PaperIIClean.Manuscript.ToricGeometry
open PaperIIExternal.DicksonQuotient PaperIIExternal.NormalizedEuler
noncomputable section
universe u
/-- Compare fraction fields before specializing to the chart. Keeping
the base ring abstract avoids unfolding the chart when constructing
the scalar action of the ring on itself. -/
private theorem compare_chart_fractions
    (B F S : Type u) [CommRing B] [IsDomain B] [Field F] [Field S]
    [Algebra B F] [IsFractionRing B F] (e : FractionRing B ≃+* S) :
    ∃ g : F ≃+* S, ∀ a : B, g (algebraMap B F a) =
      e (algebraMap B (FractionRing B) a) := by
  let j := (FractionRing.algEquiv B F).symm
  refine ⟨j.toRingEquiv.trans e, ?_⟩
  intro a
  exact congrArg e (j.commutes a)

section Fixed
variable (L : Type u) [Field L] [CharZero L] (xi : ℚ) (k : ℕ)
variable [Fact (Irreducible (kummerPolynomial L (xi : L) (2*k+1)))]
local notation "A" => EulerField L (xi : L) (2*k+1)
local notation "u₁" => uCoordinate L (xi : L) (2*k+1)
local notation "v₁" => eulerHyperellipticV L (xi : L) (2*k+1)

/-- The images of the two generators of the actual affine model
generate precisely the fixed field. No abstract action is assumed. -/
theorem fixed_functions_are_fractions_with_scalars (hxi : (xi : L) ≠ 0)
    (hsep : (Module42.manuscriptBranch L (2*k+1) xi).Separable)
    (hpos : 0 < (Module42.manuscriptBranch L (2*k+1) xi).natDegree) :
    ∃ f : affineCoordinateRing L (2*k+1) xi →+* A,
      Function.Injective f ∧
      f (affineBaseCoordinate L (2*k+1) xi) = quotientZ u₁ ∧
      f (AdjoinRoot.root (branchEquation L (2*k+1) xi)) = quotientW u₁ v₁ k ∧
      (∀ c : L, f (AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c)) = algebraMap L A c) ∧
      (let S := IntermediateField.adjoin L
          (Set.range f)
       Module.finrank S A = 2 ∧
        ∀ y : A, eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ ∃ a b, f b ≠ 0 ∧ y = f a / f b) := by
  letI : CharZero A := ⟨fun a b h => Nat.cast_injective (R := L)
    ((algebraMap L A).injective (by simpa only [map_natCast] using h))⟩
  have fixed := actual_euler_fixed_field L (xi : L) k hxi
  have hw : (quotientW u₁ v₁ k)^2 =
      (Module42.manuscriptBranch A (2*k+1) xi).eval (quotientZ u₁) := by
    unfold Module42.manuscriptBranch
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add]
    have eq := fixed.2.2
    -- Match the two definitions of V before rewriting the scalar in the RHS.
    change (quotientW u₁ v₁ k)^2 =
      (quotientZ u₁-2)*((Module26.D A (2*k+1)).eval (quotientZ u₁)+
        2-4*algebraMap L A (xi : L)) at eq
    rw [map_ratCast] at eq
    exact eq
  obtain ⟨f,hf,hr⟩ := evaluate_branch (algebraMap L A) xi (2*k+1) _ _ hw
  have hz : f (affineBaseCoordinate L (2*k+1) xi) = quotientZ u₁ := by
    unfold affineBaseCoordinate
    rw [hf, Polynomial.map_X, eval_X]
  letI := affine_coordinate_isDomain_of_separable L (2*k+1) xi hsep hpos
  have inj := affine_evaluation_injective L (2*k+1) xi (quotientZ u₁)
    (quotientZ_transcendental L (xi : L) (2*k+1) (by omega) hxi) f hf
  have scalar (c : L) : f (AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c)) = algebraMap L A c := by
    rw [hf, Polynomial.map_C, eval_C]
  refine ⟨f,inj,hz,hr,scalar,?_⟩
  have e := generated_field L (2*k+1) xi (quotientZ u₁) f hf
  rw [hz,hr] at e
  -- Transport one predicate on intermediate fields. Rewriting underneath
  -- finrank would also have to transport its dependent module instances.
  let R : IntermediateField L A → Prop := fun S =>
    Module.finrank S A = 2 ∧
      ∀ y : A, eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ y ∈ S
  have hfixed : R (IntermediateField.adjoin L
      ({quotientZ u₁, quotientW u₁ v₁ k} : Set A)) := ⟨fixed.1, fixed.2.1⟩
  have hg : R (IntermediateField.adjoin L (Set.range f)) := (congrArg R e).mpr hfixed
  have base (c : L) : ∃ a, f a = algebraMap L A c := by
    refine ⟨AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c), ?_⟩
    exact scalar c
  exact ⟨hg.1,fun y => (hg.2 y).trans (PaperIIExternal.Prop15.fractions_of_image f base y)⟩

theorem fixed_functions_are_fractions (hxi : (xi : L) ≠ 0)
    (hsep : (Module42.manuscriptBranch L (2*k+1) xi).Separable)
    (hpos : 0 < (Module42.manuscriptBranch L (2*k+1) xi).natDegree) :
    ∃ f : affineCoordinateRing L (2*k+1) xi →+* A,
      Function.Injective f ∧
      f (affineBaseCoordinate L (2*k+1) xi) = quotientZ u₁ ∧
      f (AdjoinRoot.root (branchEquation L (2*k+1) xi)) = quotientW u₁ v₁ k ∧
      (let S := IntermediateField.adjoin L
          (Set.range f)
       Module.finrank S A = 2 ∧
        ∀ y : A, eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ ∃ a b, f b ≠ 0 ∧ y = f a / f b) := by
  obtain ⟨f, hf, hz, hw, _, h⟩ :=
    fixed_functions_are_fractions_with_scalars L xi k hxi hsep hpos
  exact ⟨f, hf, hz, hw, h⟩

/-- The actual affine coordinate ring has fraction field the invariant Euler
field. The equivalence retains both coordinate images and the base constants.
The constant formula is explicit so that the later projective comparison
can check the scalar tower rather than assume an algebra equivalence. -/
theorem actual_dickson_fraction_equiv (hxi : (xi : L) ≠ 0)
    (hsep : (Module42.manuscriptBranch L (2*k+1) xi).Separable)
    (hpos : 0 < (Module42.manuscriptBranch L (2*k+1) xi).natDegree) :
    ∃ f : affineCoordinateRing L (2*k+1) xi →+* A,
      Function.Injective f ∧
      f (affineBaseCoordinate L (2*k+1) xi) = quotientZ u₁ ∧
      f (AdjoinRoot.root (branchEquation L (2*k+1) xi)) = quotientW u₁ v₁ k ∧
      (let S := IntermediateField.adjoin L (Set.range f)
       Module.finrank S A = 2 ∧
       (∀ y : A, eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ y ∈ S) ∧
       ∃ e : FractionRing (affineCoordinateRing L (2*k+1) xi) ≃+* S,
         (∀ a, (e (algebraMap (affineCoordinateRing L (2*k+1) xi)
           (FractionRing (affineCoordinateRing L (2*k+1) xi)) a) : A) = f a) ∧
         (∀ c : L, (e (algebraMap (affineCoordinateRing L (2*k+1) xi)
           (FractionRing (affineCoordinateRing L (2*k+1) xi))
           (AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c))) : A) =
             algebraMap L A c)) := by
  let R := affineCoordinateRing L (2*k+1) xi
  letI : IsDomain R := affine_coordinate_isDomain_of_separable L (2*k+1) xi hsep hpos
  obtain ⟨f, hf, hz, hw, hc, h⟩ :=
    fixed_functions_are_fractions_with_scalars L xi k hxi hsep hpos
  let S := IntermediateField.adjoin L (Set.range f)
  have base (c : L) : ∃ a, f a = algebraMap L A c :=
    ⟨AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c), hc c⟩
  have hm (y : A) : y ∈ S ↔ ∃ a b, f b ≠ 0 ∧ y = f a / f b :=
    PaperIIExternal.Prop15.fractions_of_image f base y
  let g : R →+* S :=
    { toFun := fun a => ⟨f a, IntermediateField.subset_adjoin L _ ⟨a,rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f a b)
      map_mul' := fun a b => Subtype.ext (map_mul f a b) }
  have hg : Function.Injective g := by
    intro a b hab
    exact hf (congrArg (fun z : S => (z : A)) hab)
  let l : FractionRing R →+* S := IsFractionRing.lift hg
  have hl (a : R) : l (algebraMap R (FractionRing R) a) = g a :=
    IsFractionRing.lift_algebraMap hg a
  have hs : Function.Surjective l := by
    intro y
    obtain ⟨a,b,_,hy⟩ := (hm (y : A)).mp y.property
    refine ⟨algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b, ?_⟩
    rw [map_div₀, hl, hl]
    apply Subtype.ext
    change f a / f b = (y : A)
    exact hy.symm
  let e : FractionRing R ≃+* S := RingEquiv.ofBijective l ⟨l.injective,hs⟩
  have he (a : R) : (e (algebraMap R (FractionRing R) a) : A) = f a :=
    congrArg (fun z : S => (z : A)) (hl a)
  refine ⟨f,hf,hz,hw,h.1,fun y => (h.2 y).trans (hm y).symm,e,he,?_⟩
  intro c
  exact (he _).trans (hc c)


/-- Upgrade the verified ring equivalence to an L-algebra equivalence
using the canonical composite from constants through the affine chart
to its fraction ring. Keep the actual coordinate images and degree
so the resulting morphism can be used in the curve anti-equivalence. -/
theorem actual_dickson_fraction_algEquiv (hxi : (xi : L) ≠ 0)
    (hsep : (Module42.manuscriptBranch L (2*k+1) xi).Separable)
    (hpos : 0 < (Module42.manuscriptBranch L (2*k+1) xi).natDegree) :
    let R := affineCoordinateRing L (2*k+1) xi
    letI : Algebra L (FractionRing R) :=
      ((algebraMap R (FractionRing R)).comp
        ((AdjoinRoot.of (branchEquation L (2*k+1) xi)).comp
          (Polynomial.C : L →+* L[X]))).toAlgebra
    ∃ f : R →+* A,
      Function.Injective f ∧
      f (affineBaseCoordinate L (2*k+1) xi) = quotientZ u₁ ∧
      f (AdjoinRoot.root (branchEquation L (2*k+1) xi)) = quotientW u₁ v₁ k ∧
      (let S := IntermediateField.adjoin L (Set.range f)
       Module.finrank S A = 2 ∧
       (∀ y : A, eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ y ∈ S) ∧
       ∃ e : FractionRing R ≃ₐ[L] S,
         ∀ a : R, (e (algebraMap R (FractionRing R) a) : A) = f a) := by
  let R := affineCoordinateRing L (2*k+1) xi
  letI : Algebra L (FractionRing R) :=
    ((algebraMap R (FractionRing R)).comp
      ((AdjoinRoot.of (branchEquation L (2*k+1) xi)).comp
        (Polynomial.C : L →+* L[X]))).toAlgebra
  obtain ⟨f, hf, hz, hw, hd, hi, e, he, hc⟩ :=
    actual_dickson_fraction_equiv L xi k hxi hsep hpos
  let S := IntermediateField.adjoin L (Set.range f)
  let eL : FractionRing R ≃ₐ[L] S :=
    { toRingEquiv := e
      commutes' := by
        intro c
        apply Subtype.ext
        change (e (algebraMap R (FractionRing R)
          (AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c))) : A) =
            algebraMap L A c
        exact hc c }
  exact ⟨f, hf, hz, hw, hd, hi, eL, he⟩


/-- The invariant Euler field is identified with any realization of the
fraction field of the actual Dickson chart (in particular, the scheme
function field of that chart). The coefficient algebra is the composite
through the specified localization map. This does not yet identify the
structural scalar map of the glued projective curve. -/
theorem actual_dickson_realized_fraction_algEquiv
    (F : Type u) [Field F]
    [Algebra (affineCoordinateRing L (2*k+1) xi) F]
    [IsFractionRing (affineCoordinateRing L (2*k+1) xi) F]
    (hxi : (xi : L) ≠ 0)
    (hsep : (Module42.manuscriptBranch L (2*k+1) xi).Separable)
    (hpos : 0 < (Module42.manuscriptBranch L (2*k+1) xi).natDegree) :
    let R := affineCoordinateRing L (2*k+1) xi
    letI : Algebra L F :=
      ((algebraMap R F).comp
        ((AdjoinRoot.of (branchEquation L (2*k+1) xi)).comp
          (Polynomial.C : L →+* L[X]))).toAlgebra
    ∃ f : R →+* A,
      Function.Injective f ∧
      f (affineBaseCoordinate L (2*k+1) xi) = quotientZ u₁ ∧
      f (AdjoinRoot.root (branchEquation L (2*k+1) xi)) = quotientW u₁ v₁ k ∧
      (let S := IntermediateField.adjoin L (Set.range f)
       Module.finrank S A = 2 ∧
       (∀ y : A, eulerInvolution L (xi : L) (2*k+1) hxi y = y ↔ y ∈ S) ∧
       ∃ e : F ≃ₐ[L] S,
         ∀ a : R, (e (algebraMap R F a) : A) = f a) := by
  let R := affineCoordinateRing L (2*k+1) xi
  letI : IsDomain R := affine_coordinate_isDomain_of_separable L (2*k+1) xi hsep hpos
  letI : Algebra L F :=
    ((algebraMap R F).comp
      ((AdjoinRoot.of (branchEquation L (2*k+1) xi)).comp
        (Polynomial.C : L →+* L[X]))).toAlgebra
  obtain ⟨f, hf, hz, hw, hd, hi, e, he, hc⟩ :=
    actual_dickson_fraction_equiv L xi k hxi hsep hpos
  let S := IntermediateField.adjoin L (Set.range f)
  let e₀ : FractionRing R ≃ₐ[R] F := FractionRing.algEquiv R F
  let eL : F ≃ₐ[L] S :=
    { toRingEquiv := e₀.symm.toRingEquiv.trans e
      commutes' := by
        intro c
        apply Subtype.ext
        change (e (e₀.symm (algebraMap R F
          (AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c)))) : A) =
            algebraMap L A c
        rw [e₀.symm.commutes]
        exact hc c }
  refine ⟨f, hf, hz, hw, hd, hi, eL, ?_⟩
  intro a
  change (e (e₀.symm (algebraMap R F a)) : A) = f a
  rw [e₀.symm.commutes]
  exact he a

/-- The fraction field of the affine chart lands in exactly the
two-generator subfield used in the global projective quotient. The
identification also records the pullbacks of both coordinates. -/
theorem quotient_coordinate_fraction_iso
    (F : Type u) [Field F]
    [Algebra (affineCoordinateRing L (2*k+1) xi) F]
    [IsFractionRing (affineCoordinateRing L (2*k+1) xi) F]
    (hxi : (xi : L) ≠ 0)
    (hsep : (Module42.manuscriptBranch L (2*k+1) xi).Separable)
    (hpos : 0 < (Module42.manuscriptBranch L (2*k+1) xi).natDegree) :
    let R := affineCoordinateRing L (2*k+1) xi
    letI : Algebra L F :=
      ((algebraMap R F).comp
        ((AdjoinRoot.of (branchEquation L (2*k+1) xi)).comp
          (Polynomial.C : L →+* L[X]))).toAlgebra
    let D := IntermediateField.adjoin L ({quotientZ u₁, quotientW u₁ v₁ k} : Set A)
    ∃ e : F ≃ₐ[L] D,
      (e (algebraMap R F (affineBaseCoordinate L (2*k+1) xi)) : A) = quotientZ u₁ ∧
      (e (algebraMap R F (AdjoinRoot.root (branchEquation L (2*k+1) xi))) : A) =
        quotientW u₁ v₁ k := by
  let R := affineCoordinateRing L (2*k+1) xi
  letI : Algebra L F :=
    ((algebraMap R F).comp
      ((AdjoinRoot.of (branchEquation L (2*k+1) xi)).comp
        (Polynomial.C : L →+* L[X]))).toAlgebra
  let D := IntermediateField.adjoin L ({quotientZ u₁, quotientW u₁ v₁ k} : Set A)
  change ∃ e : F ≃ₐ[L] D,
      (e (algebraMap R F (affineBaseCoordinate L (2*k+1) xi)) : A) = quotientZ u₁ ∧
      (e (algebraMap R F (AdjoinRoot.root (branchEquation L (2*k+1) xi))) : A) =
        quotientW u₁ v₁ k
  obtain ⟨f,_,hz,hw,_,fixed,e,he⟩ :=
    actual_dickson_realized_fraction_algEquiv L xi k F hxi hsep hpos
  have same : IntermediateField.adjoin L (Set.range f) = D := by
    ext y
    exact (fixed y).symm.trans ((actual_euler_fixed_field L (xi : L) k hxi).2.1 y)
  rw [← same]
  exact ⟨e,(he _).trans hz,(he _).trans hw⟩

section GluedFunctionField
open AlgebraicGeometry CategoryTheory
variable (g : ℕ)
variable (hd : (Module42.manuscriptBranch L (2*k+1) xi).natDegree = 2*g+2)
local notation "R" => affineCoordinateRing L (2*k+1) xi
local notation "Xc" => gluedQuotientCurve L (2*k+1) g xi hd
local notation "ic" => curveAffineChartInclusion L (2*k+1) g xi hd
local notation "sc" => gluedCurveStructure L (2*k+1) g xi hd
local notation "U0" => (ic ''ᵁ ⊤)
local notation "D" => IntermediateField.adjoin L ({quotientZ u₁, quotientW u₁ v₁ k} : Set A)

set_option backward.isDefEq.respectTransparency false in
/-- The structural morphism of the actual glued curve, restricted to
the actual finite chart, is the morphism induced by the constant map
used in the affine fraction-field comparison. -/
theorem quotient_affine_structural_map :
    ic ≫ sc = Spec.map (CommRingCat.ofHom
      ((AdjoinRoot.of (branchEquation L (2*k+1) xi)).comp
        (Polynomial.C : L →+* L[X]))) := by
  change (quotientCurveGlueData L (2*k+1) g xi hd).ι (ULift.up false) ≫
    sc = _
  rw [glued_curve_structure_left, affineCoverMap, baseAffineStructure,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compare the function field of the actual glued projective curve
with the invariant Euler field. The L-algebra is the structural map
of the glued curve, not an unrelated scalar action chosen on a
fraction-field presentation. Both affine coordinate germs are retained. -/
theorem glued_dickson_function_field_iso (hxi : (xi : L) ≠ 0)
    (hs : (Module42.manuscriptBranch L (2*k+1) xi).Separable) :
    letI : IsIntegral Xc := glued_curve_integral L (2*k+1) g xi hd hs
    letI : Nonempty U0 := (glued_curve_nonempty_charts L (2*k+1) g xi hd hs).1
    letI : Nonempty (⊤ : (Xc).Opens) := ⟨⟨genericPoint Xc, trivial⟩⟩
    letI : Algebra L (Scheme.functionField Xc) :=
      ((Scheme.germToFunctionField Xc ⊤).hom.comp (structuralCoefficient sc)).toAlgebra
    ∃ e : (Scheme.functionField Xc) ≃ₐ[L] D,
      (e (Scheme.germToFunctionField Xc U0 ((affineOpenSectionIso ic).inv
        (affineBaseCoordinate L (2*k+1) xi))) : A) = quotientZ u₁ ∧
      (e (Scheme.germToFunctionField Xc U0 ((affineOpenSectionIso ic).inv
        (AdjoinRoot.root (branchEquation L (2*k+1) xi)))) : A) =
        quotientW u₁ v₁ k := by
  letI : IsIntegral Xc := glued_curve_integral L (2*k+1) g xi hd hs
  letI : Nonempty U0 := (glued_curve_nonempty_charts L (2*k+1) g xi hd hs).1
  letI : Nonempty (⊤ : (Xc).Opens) := ⟨⟨genericPoint Xc, trivial⟩⟩
  letI : Algebra L (Scheme.functionField Xc) :=
    ((Scheme.germToFunctionField Xc ⊤).hom.comp (structuralCoefficient sc)).toAlgebra
  let t : R ≃+* Γ(Xc,U0) := (affineOpenSectionIso ic).symm.commRingCatIsoToRingEquiv
  letI : Algebra R (Scheme.functionField Xc) :=
    ((Scheme.germToFunctionField Xc U0).hom.comp t.toRingHom).toAlgebra
  have hU : IsAffineOpen U0 := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact isAffineOpen_opensRange ic
  letI : IsFractionRing Γ(Xc,U0) (Scheme.functionField Xc) :=
    functionField_isFractionRing_of_isAffineOpen Xc U0 hU
  letI : IsFractionRing R (Scheme.functionField Xc) :=
    IsFractionRing.of_ringEquiv_left t (fun _ => rfl)
  have hscalar (c : L) :
      algebraMap R (Scheme.functionField Xc)
        (AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c)) =
      algebraMap L (Scheme.functionField Xc) c := by
    have h := structural_coefficient_affine sc ic _
      (quotient_affine_structural_map L xi k g hd) c
    have hv := congrArg (fun x => (affineOpenSectionIso ic).inv x) h
    rw [Iso.hom_inv_id_apply] at hv
    change Scheme.germToFunctionField Xc U0
      ((affineOpenSectionIso ic).inv
        (AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c))) =
      Scheme.germToFunctionField Xc ⊤ (structuralCoefficient sc c)
    change scalarSectionAt Xc (structuralCoefficient sc c) U0 =
      (affineOpenSectionIso ic).inv
        (AdjoinRoot.of (branchEquation L (2*k+1) xi) (C c)) at hv
    rw [← hv]
    exact PaperIIClean.Manuscript.AffineVanishing.germ_restriction_function_field
      Xc (homOfLE le_top) (structuralCoefficient sc c)
  have hpos : 0 < (Module42.manuscriptBranch L (2*k+1) xi).natDegree := by omega
  -- Supply the domain structure at the chart, as in the abstract
  -- fraction comparison. This keeps inference local to the chart.
  letI : IsDomain R := affine_coordinate_isDomain_of_separable L (2*k+1) xi hs hpos
  -- Work over R and with the underlying ring equivalence, avoiding a
  -- second Algebra L instance on the scheme function field.
  obtain ⟨f, hf, hz, hw, hdeg, fixed, e, he, hc⟩ :=
    actual_dickson_fraction_equiv L xi k hxi hs hpos
  let S := IntermediateField.adjoin L (Set.range f)
  obtain ⟨g₀,hg₀⟩ := compare_chart_fractions R (Scheme.functionField Xc) S e
  let eL : (Scheme.functionField Xc) ≃ₐ[L] S :=
    { toRingEquiv := g₀
      commutes' := by
        intro c
        apply Subtype.ext
        change (g₀ (algebraMap L (Scheme.functionField Xc) c) : A) = algebraMap L A c
        rw [← hscalar c, hg₀]
        exact hc c }
  have heL (a : R) : (eL (algebraMap R (Scheme.functionField Xc) a) : A) = f a := by
    exact (congrArg (fun y : S => (y : A)) (hg₀ a)).trans (he a)
  have same : IntermediateField.adjoin L (Set.range f) = D := by
    ext y
    exact (fixed y).symm.trans ((actual_euler_fixed_field L (xi : L) k hxi).2.1 y)
  rw [← same]
  refine ⟨eL, ?_, ?_⟩
  · change (eL (algebraMap R (Scheme.functionField Xc)
      (affineBaseCoordinate L (2*k+1) xi)) : A) = quotientZ u₁
    exact (heL _).trans hz
  · change (eL (algebraMap R (Scheme.functionField Xc)
      (AdjoinRoot.root (branchEquation L (2*k+1) xi))) : A) = quotientW u₁ v₁ k
    exact (heL _).trans hw
end GluedFunctionField

end Fixed
end
end PaperIIExternal.QuotientCoordinates
#print axioms PaperIIExternal.QuotientCoordinates.fixed_functions_are_fractions

#print axioms PaperIIExternal.QuotientCoordinates.fixed_functions_are_fractions_with_scalars
#print axioms PaperIIExternal.QuotientCoordinates.actual_dickson_fraction_equiv

#print axioms PaperIIExternal.QuotientCoordinates.actual_dickson_fraction_algEquiv
#print axioms PaperIIExternal.QuotientCoordinates.actual_dickson_realized_fraction_algEquiv
#print axioms PaperIIExternal.QuotientCoordinates.quotient_coordinate_fraction_iso

#print axioms PaperIIExternal.QuotientCoordinates.quotient_affine_structural_map
#print axioms PaperIIExternal.QuotientCoordinates.glued_dickson_function_field_iso
