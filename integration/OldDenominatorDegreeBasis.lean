import PaperIIClean.CompletedCuspParity
import Mathlib.LinearAlgebra.Dimension.Domain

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

/-- The actual old-denominator map respects the polynomial base square
for every coefficient polynomial, not only the generator. -/
theorem actual_old_affine_base_square (L : Type u) [Field L] [CharZero L]
    (n k : ℕ) (xi : ℚ) :
    (oldAffineRingMap L n k xi).comp
      (algebraMap (Polynomial L) (affineCoordinateRing L n xi)) =
    (algebraMap (Polynomial L) (affineCoordinateRing L (n*(2*k+1)) xi)).comp
      (Polynomial.compRingHom (PaperIIClean.Module26.D L (2*k+1))) := by
  ext p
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

end
end PaperIIExternal.OldDegree
#print axioms PaperIIExternal.OldDegree.monic_substitution_basis
#print axioms PaperIIExternal.OldDegree.monic_substitution_finrank
#print axioms PaperIIExternal.OldDegree.actual_dickson_affine_rank_two
#print axioms PaperIIExternal.OldDegree.actual_old_affine_base_square
#print axioms PaperIIExternal.OldDegree.double_cover_tower_degree
