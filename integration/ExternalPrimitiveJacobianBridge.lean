/-! Append after ExternalDicksonJacobian and ExternalJacobianBridge,
with PrimitiveGeometryCore imported. The source and target are the
actual Mordell Jacobians of the two manuscript curves. The maps i and
q must be proved to be the relative Picard pullback and norm of the
actual old-denominator morphism. This is not yet a certificate of B. -/
namespace PaperIIExternal
open AlgebraicGeometry CategoryTheory Polynomial
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricGeometry
open PaperIIExternal.PrimitiveGeometry
noncomputable section
universe u
variable (L : Type u) [Field L] [CharZero L] (n k g h : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (PaperIIClean.Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
variable (hs : (PaperIIClean.Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable)
variable (ht : (PaperIIClean.Module42.manuscriptBranch L n xi).Separable)
local notation "Jnew" => dicksonJacobianGroup L (n*(2*k+1)) g xi hd hs
local notation "Jold" => dicksonJacobianGroup L n h xi he ht
variable (q : Jnew.X ⟶ Jold.X) (i : Jold.X ⟶ Jnew.X)

/-- The actual closed scheme in the actual high-level Jacobian;
no supplied isogeny factor B is used. -/
def dicksonPrimitiveImageScheme : Scheme.{u} :=
  complementImage q i (2*(k : ℤ)+1)

theorem dickson_primitive_image_factorization :
    complementProjection q i (2*(k : ℤ)+1) ≫
      complementInclusion q i (2*(k : ℤ)+1) =
      (oldComplement q i (2*(k : ℤ)+1)).left :=
  complement_factorization q i _

theorem dickson_primitive_norm_zero [IsMonHom q]
    (hn : i ≫ q = (𝟙 Jold.X)^(2*(k : ℤ)+1)) :
    oldComplement q i (2*(k : ℤ)+1) ≫ q = 1 :=
  old_complement_norm_zero q i _ hn

end
end PaperIIExternal
#print axioms PaperIIExternal.dicksonPrimitiveImageScheme
#print axioms PaperIIExternal.dickson_primitive_image_factorization
#print axioms PaperIIExternal.dickson_primitive_norm_zero
