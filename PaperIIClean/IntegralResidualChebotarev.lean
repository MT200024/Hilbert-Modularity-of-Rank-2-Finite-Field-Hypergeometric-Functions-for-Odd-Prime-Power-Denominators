import PaperIIClean.CertificationResidual24_2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! #24/#2: form the residual action by applying the reduction ring
homomorphism to the matrix of the same integral lattice. The
existence and identification of that lattice, actual good-prime
Euler trace and Chebotarev remain the geometric/arithmetic inputs. -/
namespace PaperIIClean.Manuscript.DirectResidual
noncomputable section
variable {R k G : Type*} [CommRing R] [Field k] [Group G]
def latticeReduction (red : R →+* k)
    (rho : G →* Matrix (Fin 2) (Fin 2) R) :
    G →* Matrix (Fin 2) (Fin 2) k :=
  red.mapMatrix.toMonoidHom.comp rho

theorem lattice_reduction_coefficients (red : R →+* k)
    (rho : G →* Matrix (Fin 2) (Fin 2) R) (g : G) :
    Matrix.trace (latticeReduction red rho g) = red (Matrix.trace (rho g)) ∧
    (latticeReduction red rho g).det = red (rho g).det ∧
    (latticeReduction red rho g).charpoly = (rho g).charpoly.map red := by
  refine ⟨?_,?_,?_⟩
  · exact (AddMonoidHom.map_trace red (rho g)).symm
  · exact (red.map_det (rho g)).symm
  · exact Matrix.charpoly_map (rho g) red

end
end PaperIIClean.Manuscript.DirectResidual
#print axioms PaperIIClean.Manuscript.DirectResidual.latticeReduction
#print axioms PaperIIClean.Manuscript.DirectResidual.lattice_reduction_coefficients
