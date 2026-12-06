import PaperIIClean.SevenAutomorphic48
import PaperIIClean.ResidualFrobeniusDensity

/-! #48/#1: actual covariant arithmetic Frobenius to cohomological
geometric Frobenius normalization, using a matrix inverse and dual.
Twisting the dual twice by the same quadratic character recovers
the original representation. Automorphic attachment and global
compatibility still require the cited theorems. -/
namespace PaperIIClean.Manuscript.AutomorphicTwist
noncomputable section
variable {E G V : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V]

theorem quadratic_twist_twice
    (rho : Representation E G V) (chi : G →* Eˣ)
    (hchi : ∀ g, (chi g : E) * (chi g : E) = 1) :
    representationTwist (representationTwist rho chi) chi = rho := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  change (chi g : E) • ((chi g : E) • rho g v) = rho g v
  rw [smul_smul,hchi,one_smul]

theorem geometric_dual_frobenius_charpoly
    (arith : Matrix (Fin 2) (Fin 2) E)
    (geom : Matrix (Fin 2) (Fin 2) E)
    (dualGeom : Matrix (Fin 2) (Fin 2) E)
    (hgeom : geom = arith⁻¹) (hunit : IsUnit arith.det)
    (hdual : dualGeom = (geom⁻¹).transpose) :
    dualGeom.charpoly = arith.charpoly := by
  rw [hdual,hgeom,Matrix.nonsing_inv_nonsing_inv arith hunit, Matrix.charpoly_transpose]

end
end PaperIIClean.Manuscript.AutomorphicTwist
#print axioms PaperIIClean.Manuscript.AutomorphicTwist.quadratic_twist_twice
#print axioms PaperIIClean.Manuscript.AutomorphicTwist.geometric_dual_frobenius_charpoly
