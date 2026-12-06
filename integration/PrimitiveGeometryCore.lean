import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Variety
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Construct the actual scheme-theoretic image of the cleared old-part
complement on a commutative group scheme. For the manuscript the two
group schemes are the Dickson Jacobians of levels N and N/p. The
relative Picard norm and pullback must still be instantiated on them.
No arbitrary primitive abelian variety is an input to this construction. -/
namespace PaperIIExternal.PrimitiveGeometry
open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
universe u
variable {L : Type u} [Field L]
variable {A C : Over (Spec (CommRingCat.of L))} [GrpObj A] [GrpObj C]
  [IsCommMonObj A] [IsCommMonObj C]

/-- In additive notation this is [d] - pullback ∘ norm. Multiplication
of morphisms here is pointwise group addition, not composition. -/
def oldComplement (q : A ⟶ C) (i : C ⟶ A) (d : ℤ) : A ⟶ A :=
  (𝟙 A)^d * (q ≫ i)⁻¹

theorem old_complement_norm_zero (q : A ⟶ C) (i : C ⟶ A)
    [IsMonHom q] (d : ℤ) (h : i ≫ q = (𝟙 C)^d) :
    oldComplement q i d ≫ q = 1 := by
  unfold oldComplement
  rw [MonObj.mul_comp, GrpObj.zpow_comp, GrpObj.inv_comp, Category.id_comp,
    Category.assoc, h, GrpObj.comp_zpow, Category.comp_id, mul_inv_cancel]

theorem old_complement_pullback_zero (q : A ⟶ C) (i : C ⟶ A)
    [IsMonHom i] (d : ℤ) (h : i ≫ q = (𝟙 C)^d) :
    i ≫ oldComplement q i d = 1 := by
  unfold oldComplement
  rw [MonObj.comp_mul, GrpObj.comp_zpow, GrpObj.comp_inv, Category.comp_id,
    ← Category.assoc, h, GrpObj.zpow_comp, Category.id_comp, mul_inv_cancel]

/-- No chosen B: use the scheme-theoretic image of the actual
cleared complement endomorphism. -/
def complementImage (q : A ⟶ C) (i : C ⟶ A) (d : ℤ) : Scheme.{u} :=
  (oldComplement q i d).left.image

def complementInclusion (q : A ⟶ C) (i : C ⟶ A) (d : ℤ) :
    complementImage q i d ⟶ A.left :=
  (oldComplement q i d).left.imageι

def complementProjection (q : A ⟶ C) (i : C ⟶ A) (d : ℤ) :
    A.left ⟶ complementImage q i d :=
  (oldComplement q i d).left.toImage

theorem complement_factorization (q : A ⟶ C) (i : C ⟶ A) (d : ℤ) :
    complementProjection q i d ≫ complementInclusion q i d =
      (oldComplement q i d).left :=
  (oldComplement q i d).left.toImage_imageι

theorem complement_closed (q : A ⟶ C) (i : C ⟶ A) (d : ℤ) :
    IsClosedImmersion (complementInclusion q i d) := by
  change IsClosedImmersion (oldComplement q i d).left.ker.subschemeι
  infer_instance

theorem complement_geometry (q : A ⟶ C) (i : C ⟶ A) (d : ℤ)
    [IsIntegral A.left] [IsProper A.hom]
    [QuasiCompact (oldComplement q i d).left] :
    IsIntegral (complementImage q i d) ∧
      IsProper (complementInclusion q i d ≫ A.hom) := by
  unfold complementImage complementInclusion
  exact ⟨inferInstance, inferInstance⟩

/-- Restrict any endomorphism commuting with the cleared complement to
its actual closed image. This is a scheme morphism, not just a map
of vector spaces. -/
def restrictToComplement (q : A ⟶ C) (i : C ⟶ A) (d : ℤ)
    (T : A ⟶ A)
    (h : (oldComplement q i d).left ≫ T.left =
      T.left ≫ (oldComplement q i d).left) :
    complementImage q i d ⟶ complementImage q i d :=
  Scheme.Hom.imageMap _ _ T.left T.left h

theorem restrict_complement_intertwines (q : A ⟶ C) (i : C ⟶ A) (d : ℤ)
    (T : A ⟶ A)
    (h : (oldComplement q i d).left ≫ T.left =
      T.left ≫ (oldComplement q i d).left) :
    restrictToComplement q i d T h ≫ complementInclusion q i d =
      complementInclusion q i d ≫ T.left :=
  Scheme.Hom.imageMap_imageι _ _ _ _ h

theorem complement_projection_intertwines (q : A ⟶ C) (i : C ⟶ A) (d : ℤ)
    (T : A ⟶ A)
    (h : (oldComplement q i d).left ≫ T.left =
      T.left ≫ (oldComplement q i d).left) :
    complementProjection q i d ≫ restrictToComplement q i d T h =
      T.left ≫ complementProjection q i d :=
  Scheme.Hom.toImage_imageMap _ _ _ _ h

/-- Compatibility with the actual norm and pullback maps implies
commutation with the cleared primitive complement. Neither commutation
with the complement nor a primitive factor is an independent premise. -/
theorem old_complement_commutes_of_compatibility
    (q : A ⟶ C) (i : C ⟶ A) (d : ℤ)
    (T : A ⟶ A) (S : C ⟶ C) [IsMonHom T]
    (hq : q ≫ S = T ≫ q) (hi : i ≫ T = S ≫ i) :
    oldComplement q i d ≫ T = T ≫ oldComplement q i d := by
  have h : (q ≫ i) ≫ T = T ≫ (q ≫ i) := by
    calc
      (q ≫ i) ≫ T = q ≫ (i ≫ T) := Category.assoc _ _ _
      _ = q ≫ (S ≫ i) := by rw [hi]
      _ = (q ≫ S) ≫ i := (Category.assoc _ _ _).symm
      _ = (T ≫ q) ≫ i := by rw [hq]
      _ = T ≫ (q ≫ i) := Category.assoc _ _ _
  unfold oldComplement
  rw [MonObj.mul_comp, GrpObj.zpow_comp, GrpObj.inv_comp,
    Category.id_comp, MonObj.comp_mul, GrpObj.comp_zpow,
    GrpObj.comp_inv, Category.comp_id, h]

/-- The same compatibility constructs an endomorphism of the actual
closed image, as a scheme morphism. The remaining abelian-variety
and cyclotomic minimal-polynomial correspondence is not assumed here. -/
def compatibleComplementEndomorphism
    (q : A ⟶ C) (i : C ⟶ A) (d : ℤ)
    (T : A ⟶ A) (S : C ⟶ C) [IsMonHom T]
    (hq : q ≫ S = T ≫ q) (hi : i ≫ T = S ≫ i) :
    complementImage q i d ⟶ complementImage q i d :=
  restrictToComplement q i d T
    (congrArg (fun f : A ⟶ A => f.left)
      (old_complement_commutes_of_compatibility q i d T S hq hi))

theorem compatible_complement_inclusion
    (q : A ⟶ C) (i : C ⟶ A) (d : ℤ)
    (T : A ⟶ A) (S : C ⟶ C) [IsMonHom T]
    (hq : q ≫ S = T ≫ q) (hi : i ≫ T = S ≫ i) :
    compatibleComplementEndomorphism q i d T S hq hi ≫
      complementInclusion q i d = complementInclusion q i d ≫ T.left :=
  restrict_complement_intertwines q i d T _

end
end PaperIIExternal.PrimitiveGeometry
#print axioms PaperIIExternal.PrimitiveGeometry.oldComplement
#print axioms PaperIIExternal.PrimitiveGeometry.old_complement_norm_zero
#print axioms PaperIIExternal.PrimitiveGeometry.old_complement_pullback_zero
#print axioms PaperIIExternal.PrimitiveGeometry.complementImage
#print axioms PaperIIExternal.PrimitiveGeometry.complementInclusion
#print axioms PaperIIExternal.PrimitiveGeometry.complementProjection
#print axioms PaperIIExternal.PrimitiveGeometry.complement_factorization
#print axioms PaperIIExternal.PrimitiveGeometry.complement_closed
#print axioms PaperIIExternal.PrimitiveGeometry.complement_geometry
#print axioms PaperIIExternal.PrimitiveGeometry.restrictToComplement
#print axioms PaperIIExternal.PrimitiveGeometry.restrict_complement_intertwines
#print axioms PaperIIExternal.PrimitiveGeometry.complement_projection_intertwines

#print axioms PaperIIExternal.PrimitiveGeometry.old_complement_commutes_of_compatibility
#print axioms PaperIIExternal.PrimitiveGeometry.compatibleComplementEndomorphism
#print axioms PaperIIExternal.PrimitiveGeometry.compatible_complement_inclusion
