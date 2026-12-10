import PaperIIClean.CompletedCuspParity
import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Algebraic.Integral

/-! Exact-degree development for the actual old-denominator morphism.
The polynomial substitution basis proof is adapted from the pinned Stacks
formalization of Tag 02ER (Exercises/PolynomialSubstitution.lean), generalizing
the universe. The affine rank-two and base-square statements below refer to
the actual manuscript rings. The final function-field identification is
not assumed or claimed. -/
namespace PaperIIExternal.OldDegree
open Polynomial
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
universe u

theorem monic_substitution_basis (R : Type u) [CommRing R] [Nontrivial R]
    (h : Polynomial R) (hh : h.Monic) (hd : 0 < h.natDegree) :
    letI : Algebra (Polynomial R) (Polynomial R) :=
      (Polynomial.aeval h).toRingHom.toAlgebra
    letI : Module (Polynomial R) (Polynomial R) :=
      ((Polynomial.aeval h).toRingHom.toAlgebra).toModule
    Nonempty (Module.Basis (Fin h.natDegree) (Polynomial R) (Polynomial R)) := by
  let q : R[X][X] := h.map (algebraMap R R[X]) - C (X : R[X])
  have hqdeg : q.natDegree = h.natDegree := by
    simp only [q, natDegree_sub_C]
    exact natDegree_map_eq_of_injective C_injective h
  have hqmonic : q.Monic := by
    have hm : (h.map (algebraMap R R[X])).Monic := hh.map _
    refine hm.sub_of_left (degree_C_le.trans_lt ?_)
    rw [degree_eq_natDegree hm.ne_zero,
      natDegree_map_eq_of_injective (f := algebraMap R R[X]) C_injective]
    exact_mod_cast hd
  let φ : R[X] →+* ULift.{u} R[X] := ULift.ringEquiv.symm.toRingHom.comp (aeval h).toRingHom
  have hroot : eval₂ φ (ULift.up X) q = 0 := by
    have : φ.comp (algebraMap R R[X]) = ULift.ringEquiv.symm.toRingHom.comp C := by
      ext
      simp [φ]
    simp only [q]
    rw [eval₂_sub, eval₂_map, eval₂_C, this,
      show (ULift.up X : ULift.{u} R[X]) = ULift.ringEquiv.symm.toRingHom X from rfl,
      ← hom_eval₂, eval₂_C_X, sub_eq_zero]
    simp [φ]
  let ψ : ULift.{u} R[X] →+* AdjoinRoot q :=
    (eval₂RingHom (algebraMap R _) (AdjoinRoot.root _)).comp ULift.ringEquiv.toRingHom
  have hψφ : ψ.comp φ = algebraMap R[X] (AdjoinRoot q) := by
    refine ringHom_ext (fun r => ?_) ?_
    · change eval₂ (algebraMap R _) (AdjoinRoot.root _) (aeval h (C r)) = _
      rw [aeval_C, algebraMap_eq, eval₂_C, IsScalarTower.algebraMap_apply R R[X], algebraMap_eq]
    · change eval₂ (algebraMap R _) (AdjoinRoot.root _) (aeval h X) = _
      rw [aeval_X, IsScalarTower.algebraMap_eq R R[X] (AdjoinRoot _), AdjoinRoot.algebraMap_eq]
      simpa only [q, eval₂_sub, eval₂_map, eval₂_C, sub_eq_zero] using AdjoinRoot.eval₂_root q
  let : Algebra R[X] (ULift.{u} R[X]) := φ.toAlgebra
  let : Module R[X] (ULift.{u} R[X]) := φ.toAlgebra.toModule
  let toB := AdjoinRoot.liftAlgHom q (Algebra.ofId R[X] (ULift.{u} R[X])) (ULift.up X) hroot
  let fromB : ULift.{u} R[X] →ₐ[R[X]] AdjoinRoot q :=
    { toRingHom := ψ, commutes' := RingHom.congr_fun hψφ }
  have htoRoot : toB (AdjoinRoot.root _) = ULift.up X := AdjoinRoot.liftAlgHom_root ..
  have hfromRoot : fromB (ULift.up X) = AdjoinRoot.root _ := eval₂_X _ _
  have htofrom (x : ULift.{u} R[X]) : toB (fromB x) = x := by
    obtain ⟨p⟩ := x
    apply ULift.down_injective
    have : ULift.ringEquiv.toRingHom.comp (toB.toRingHom.comp (ψ.comp
        ULift.ringEquiv.symm.toRingHom)) = RingHom.id R[X] := by
      refine ringHom_ext (fun r => ?_) ?_
      · change (toB (eval₂ (algebraMap R _) (AdjoinRoot.root _) (C r))).down = C r
        rw [eval₂_C, IsScalarTower.algebraMap_apply R R[X], toB.commutes]
        change aeval h (algebraMap R R[X] r) = C r
        simp
      · change (toB (eval₂ (algebraMap R _) (AdjoinRoot.root _) X)).down = X
        rw [eval₂_X, htoRoot]
    exact DFunLike.congr_fun this p
  let e : AdjoinRoot q ≃ₐ[R[X]] ULift.{u} R[X] :=
    AlgEquiv.ofAlgHom toB fromB (AlgHom.ext htofrom)
      (AdjoinRoot.algHom_ext <| by simp [htoRoot, hfromRoot])
  let bU := ((AdjoinRoot.powerBasis' hqmonic).basis.map e.toLinearEquiv).reindex (finCongr hqdeg)
  let : Algebra R[X] R[X] := (aeval h).toRingHom.toAlgebra
  let : Module R[X] R[X] := ((aeval h).toRingHom.toAlgebra).toModule
  let downLin : ULift.{u} R[X] ≃ₗ[R[X]] R[X] :=
    { ULift.ringEquiv.toAddEquiv with map_smul' := fun _ _ => rfl }
  exact ⟨bU.map downLin⟩


/-- Polynomial substitution has module rank equal to the degree of the
monic substitution polynomial. -/
theorem monic_substitution_finrank (R : Type u) [CommRing R] [Nontrivial R]
    (h : Polynomial R) (hm : h.Monic) (hd : 0 < h.natDegree) :
    letI : Algebra (Polynomial R) (Polynomial R) := (Polynomial.aeval h).toRingHom.toAlgebra
    letI : Module (Polynomial R) (Polynomial R) := Algebra.toModule
    Module.finrank (Polynomial R) (Polynomial R) = h.natDegree := by
  letI : Algebra (Polynomial R) (Polynomial R) := (Polynomial.aeval h).toRingHom.toAlgebra
  letI : Module (Polynomial R) (Polynomial R) := Algebra.toModule
  obtain ⟨b⟩ := monic_substitution_basis R h hm hd
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- The actual quadratic coordinate algebra is free of rank two over its
base polynomial ring; no separability or generic-degree assumption. -/
theorem actual_dickson_affine_rank_two (L : Type u) [Field L] (N : ℕ) (xi : ℚ) :
    Module.finrank (Polynomial L) (affineCoordinateRing L N xi) = 2 := by
  let b := (AdjoinRoot.powerBasis' (branchEquation_monic L N xi)).basis
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact branchEquation_degree L N xi

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual old-denominator map respects the polynomial base square
for every coefficient polynomial, not only the generator. -/
theorem actual_old_affine_base_square (L : Type u) [Field L] [CharZero L]
    (n k : ℕ) (xi : ℚ) :
    (oldAffineRingMap L n k xi).comp
      (algebraMap (Polynomial L) (affineCoordinateRing L n xi)) =
    (algebraMap (Polynomial L) (affineCoordinateRing L (n*(2*k+1)) xi)).comp
      (Polynomial.compRingHom (PaperIIClean.Module26.D L (2*k+1))) := by
  apply RingHom.ext
  intro p
  change oldAffineRingMap L n k xi (AdjoinRoot.of (branchEquation L n xi) p) =
    oldAffineBaseMap L n k xi p
  rw [oldAffineRingMap, AdjoinRoot.lift_of]

/-- The two degree towers give the desired odd quotient once the actual
function fields and polynomial substitution have been identified.
This lemma does not assert those identifications. -/
theorem double_cover_tower_degree {K E P F : Type u}
    [Field K] [Field E] [Field P] [Field F]
    [Algebra K E] [Algebra K P] [Algebra E F] [Algebra P F]
    [Algebra K F] [IsScalarTower K E F] [IsScalarTower K P F]
    (d : ℕ) (hE : Module.finrank K E = 2)
    (hP : Module.finrank K P = d)
    (hF : Module.finrank P F = 2) :
    Module.finrank E F = d := by
  have h1 := Module.finrank_mul_finrank K E F
  have h2 := Module.finrank_mul_finrank K P F
  rw [hE] at h1
  rw [hP, hF] at h2
  omega

/-- Monicity and exact degree of the actual Dickson polynomial, derived
from Module26's recurrence, including the n=0 boundary separately. -/
theorem dickson_monic_degree_succ (L : Type u) [Field L] (n : ℕ) :
    (PaperIIClean.Module26.D L (n+1)).Monic ∧
    (PaperIIClean.Module26.D L (n+1)).natDegree = n+1 := by
  have h : ∀ j : ℕ, (PaperIIClean.Module26.D L j).natDegree = j ∧
      (PaperIIClean.Module26.D L (j+1)).Monic ∧
      (PaperIIClean.Module26.D L (j+1)).natDegree = j+1 := by
    intro j
    induction j with
    | zero =>
      simp [PaperIIClean.Module26.D_zero, PaperIIClean.Module26.D_one]
    | succ j ih =>
      have hm : (X * PaperIIClean.Module26.D L (j+1)).Monic :=
        monic_X.mul ih.2.1
      have hd : (X * PaperIIClean.Module26.D L (j+1)).natDegree = j+1+1 := by
        rw [mul_comm, natDegree_mul_X ih.2.1.ne_zero, ih.2.2]
      have hlt : (PaperIIClean.Module26.D L j).natDegree <
          (X * PaperIIClean.Module26.D L (j+1)).natDegree := by
        rw [ih.1, hd]
        omega
      refine ⟨ih.2.2, ?_, ?_⟩
      · rw [PaperIIClean.Module26.D_recurrence]
        exact hm.sub_of_left (degree_lt_degree hlt)
      · rw [PaperIIClean.Module26.D_recurrence,
          natDegree_sub_eq_left_of_natDegree_lt hlt, hd]
  exact (h n).2

/-- Exact rank of polynomial substitution by the manuscript's odd
Dickson polynomial; this is not yet the rank of the curve morphism. -/
theorem actual_dickson_substitution_rank (L : Type u) [Field L] (k : ℕ) :
    letI : Algebra (Polynomial L) (Polynomial L) :=
      (Polynomial.aeval (PaperIIClean.Module26.D L (2*k+1))).toRingHom.toAlgebra
    letI : Module (Polynomial L) (Polynomial L) := Algebra.toModule
    Module.finrank (Polynomial L) (Polynomial L) = 2*k+1 := by
  obtain ⟨hm,hd⟩ := dickson_monic_degree_succ L (2*k)
  have hp : 0 < (PaperIIClean.Module26.D L (2*k+1)).natDegree := by
    rw [hd]
    omega
  exact (monic_substitution_finrank L _ hm hp).trans hd


/-! Separate the two polynomial-ring types using ULift. This avoids the
identity algebra and substitution algebra competing for the same typeclass.
The ring maps in the square are exactly the manuscript's maps. -/

/-- A named lifted polynomial type avoids explicit universe syntax in quotations. -/
abbrev LiftedPolynomial (L : Type u) [Field L] := ULift.{u} (Polynomial L)

section ActualGenericDegree

variable (L : Type u) [Field L] [CharZero L]
variable (n k : ℕ) (xi : ℚ)
local notation "R" => Polynomial L
local notation "P" => LiftedPolynomial L
local notation "A" => affineCoordinateRing L n xi
local notation "B" => affineCoordinateRing L (n*(2*k+1)) xi
local notation "D" => PaperIIClean.Module26.D L (2*k+1)

noncomputable def liftedDicksonSubstitution : R →+* P :=
  ULift.ringEquiv.symm.toRingHom.comp (Polynomial.compRingHom D)

noncomputable def liftedSourceCoefficient : P →+* B :=
  (algebraMap R B).comp ULift.ringEquiv.toRingHom

set_option maxHeartbeats 30000000 in
set_option backward.isDefEq.respectTransparency false in
theorem lifted_dickson_substitution_rank :
    letI : Algebra R P := (liftedDicksonSubstitution L k).toAlgebra
    letI : Module R P := Algebra.toModule
    Module.finrank R P = 2*k+1 := by
  letI : Algebra R R := (Polynomial.aeval D).toRingHom.toAlgebra
  letI : Module R R := Algebra.toModule
  letI : Algebra R P := (liftedDicksonSubstitution L k).toAlgebra
  letI : Module R P := Algebra.toModule
  have hh : Module.finrank R R = 2*k+1 :=
    actual_dickson_substitution_rank L k
  have he := Algebra.finrank_eq_of_equiv_equiv
      (R₀ := R) (S₀ := R) (R₁ := R) (S₁ := P)
      (RingEquiv.refl R) (ULift.ringEquiv.symm : R ≃+* P) (by
        apply RingHom.ext
        intro x
        rfl)
  exact he.symm.trans hh

set_option maxHeartbeats 40000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem lifted_source_quadratic_rank :
    letI : Algebra P B := (liftedSourceCoefficient L n k xi).toAlgebra
    letI : Module P B := Algebra.toModule
    Module.finrank P B = 2 := by
  let standard : Algebra R B := inferInstance
  letI : Algebra P B := (liftedSourceCoefficient L n k xi).toAlgebra
  letI : Module P B := Algebra.toModule
  letI : Algebra R B := standard
  letI : Module R B := Algebra.toModule
  have he := Algebra.finrank_eq_of_equiv_equiv
    (R₀ := P) (S₀ := B) (R₁ := R) (S₁ := B)
    (ULift.ringEquiv : P ≃+* R)
    (RingEquiv.refl B) (by
      apply RingHom.ext
      intro x
      rfl)
  exact he.trans (actual_dickson_affine_rank_two L (n*(2*k+1)) xi)

set_option maxHeartbeats 40000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem actual_old_affine_rank [IsDomain A] [IsDomain B] :
    letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
    Module.finrank A B = 2*k+1 := by
  let coeff : P →+* B := liftedSourceCoefficient L n k xi
  let base : R →+* B := oldAffineBaseMap L n k xi
  let standard : Algebra R A := inferInstance
  letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
  letI : Module A B := Algebra.toModule
  letI : SMul A B := (inferInstance : Module A B).toSMul
  letI : Algebra P B := coeff.toAlgebra
  letI : Module P B := Algebra.toModule
  letI : SMul P B := (inferInstance : Module P B).toSMul
  letI : Algebra R P := (liftedDicksonSubstitution L k).toAlgebra
  letI : Module R P := Algebra.toModule
  letI : SMul R P := (inferInstance : Module R P).toSMul
  letI : Algebra R A := standard
  letI : Module R A := Algebra.toModule
  letI : SMul R A := (inferInstance : Module R A).toSMul
  letI : Algebra R B := base.toAlgebra
  -- Explicitly choose the actions from the same ring homomorphisms;
  -- the inherited ULift and AdjoinRoot actions otherwise take priority.
  letI : Module R B := Algebra.toModule
  letI : SMul R B := (inferInstance : Module R B).toSMul
  letI : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq (by
    intro x
    change oldAffineBaseMap L n k xi x =
      liftedSourceCoefficient L n k xi (liftedDicksonSubstitution L k x)
    rfl)
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (by
    change oldAffineBaseMap L n k xi =
      (oldAffineRingMap L n k xi).comp (algebraMap R A)
    exact (actual_old_affine_base_square L n k xi).symm)
  have hP : Module.finrank R P = 2*k+1 :=
    lifted_dickson_substitution_rank L k
  have hB : Module.finrank P B = 2 :=
    lifted_source_quadratic_rank L n k xi
  have hPB : FaithfulSMul P B := by
    by_contra hn
    have hz := Module.finrank_eq_zero_of_not_faithfulSMul hn
    omega
  letI : FaithfulSMul P B := hPB
  -- ULift carries the ring operations but no inferred domain instance here.
  -- Transport the domain property along the actual ring equivalence.
  letI : IsDomain P := Function.Injective.isDomain
    (ULift.ringEquiv : P ≃+* R) (ULift.ringEquiv : P ≃+* R).injective
  letI : Module.IsTorsionFree P B :=
    (Module.isTorsionFree_iff_faithfulSMul).2 hPB
  have htotal := Module.IsTorsionFree.finrank_mul_finrank R P B
  rw [hP, hB] at htotal
  have hRB : FaithfulSMul R B := by
    by_contra hn
    have hz := Module.finrank_eq_zero_of_not_faithfulSMul hn
    omega
  letI : FaithfulSMul R B := hRB
  letI : Module.Finite R A := affine_double_cover_finite n xi
  letI : Algebra.IsAlgebraic R A := inferInstance
  letI : FaithfulSMul A B :=
    Algebra.IsAlgebraic.faithfulSMul_tower_top R A B
  letI : Module.IsTorsionFree A B := inferInstance
  have hA : Module.finrank R A = 2 := actual_dickson_affine_rank_two L n xi
  have htotal' := Module.IsTorsionFree.finrank_mul_finrank R A B
  rw [hA] at htotal'
  omega

/-- The actual old-denominator coordinate-ring map is injective, not a
chosen embedding unrelated to that morphism. -/
theorem actual_old_affine_faithful [IsDomain A] [IsDomain B] :
    letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
    FaithfulSMul A B := by
  letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
  have hr : Module.finrank A B = 2*k+1 := actual_old_affine_rank L n k xi
  by_contra hn
  have hz := Module.finrank_eq_zero_of_not_faithfulSMul hn
  omega

set_option maxHeartbeats 20000000 in
/-- Fraction-field extension induced by the actual affine map. The field
degree is obtained from the actual ring rank, using the pinned localization
theorem, without a hypothesis assuming the degree. -/
theorem actual_old_affine_fraction_degree [IsDomain A] [IsDomain B] :
    letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
    letI : FaithfulSMul A B := actual_old_affine_faithful L n k xi
    letI : Algebra (FractionRing A) (FractionRing B) :=
      FractionRing.liftAlgebra A (FractionRing B)
    Module.finrank (FractionRing A) (FractionRing B) = 2*k+1 := by
  letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
  letI : FaithfulSMul A B := actual_old_affine_faithful L n k xi
  letI : Algebra (FractionRing A) (FractionRing B) :=
    FractionRing.liftAlgebra A (FractionRing B)
  exact (IsFractionRing.finrank_eq A (FractionRing A) B (FractionRing B)).trans
    (actual_old_affine_rank L n k xi)

set_option maxHeartbeats 20000000 in
/-- Specialize the coordinate fraction-field computation to the actual
separable manuscript curves using the already proved integral chart theorem.
The comparison to Scheme.functionField and global degreeOver/constant
finite locally free rank is a subsequent geometric identification. -/
theorem actual_separable_dickson_fraction_degree
    (g h : ℕ)
    (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
    (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
    (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
    (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable) :
    letI : IsDomain A := (glued_curve_integral_charts L n h xi he ht).1
    letI : IsDomain B := (glued_curve_integral_charts L (n*(2*k+1)) g xi hd hs).1
    letI : Algebra A B := (oldAffineRingMap L n k xi).toAlgebra
    letI : FaithfulSMul A B := actual_old_affine_faithful L n k xi
    letI : Algebra (FractionRing A) (FractionRing B) :=
      FractionRing.liftAlgebra A (FractionRing B)
    Module.finrank (FractionRing A) (FractionRing B) = 2*k+1 := by
  letI : IsDomain A := (glued_curve_integral_charts L n h xi he ht).1
  letI : IsDomain B := (glued_curve_integral_charts L (n*(2*k+1)) g xi hd hs).1
  exact actual_old_affine_fraction_degree L n k xi

end ActualGenericDegree

end
end PaperIIExternal.OldDegree
#print axioms PaperIIExternal.OldDegree.monic_substitution_basis
#print axioms PaperIIExternal.OldDegree.monic_substitution_finrank
#print axioms PaperIIExternal.OldDegree.actual_dickson_affine_rank_two
#print axioms PaperIIExternal.OldDegree.actual_old_affine_base_square
#print axioms PaperIIExternal.OldDegree.double_cover_tower_degree

#print axioms PaperIIExternal.OldDegree.dickson_monic_degree_succ
#print axioms PaperIIExternal.OldDegree.actual_dickson_substitution_rank

#print axioms PaperIIExternal.OldDegree.liftedDicksonSubstitution
#print axioms PaperIIExternal.OldDegree.liftedSourceCoefficient
#print axioms PaperIIExternal.OldDegree.lifted_dickson_substitution_rank
#print axioms PaperIIExternal.OldDegree.lifted_source_quadratic_rank
#print axioms PaperIIExternal.OldDegree.actual_old_affine_rank
#print axioms PaperIIExternal.OldDegree.actual_old_affine_faithful
#print axioms PaperIIExternal.OldDegree.actual_old_affine_fraction_degree
#print axioms PaperIIExternal.OldDegree.actual_separable_dickson_fraction_degree
