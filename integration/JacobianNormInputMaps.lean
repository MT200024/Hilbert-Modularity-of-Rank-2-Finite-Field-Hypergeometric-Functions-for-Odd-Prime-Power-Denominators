import JacobianNormInput

/-! Project the verified norm/pullback pair while its geometric input is
abstract. The actual Dickson wrappers can then instantiate declarations
whose result types have already been checked by the kernel. -/
open AlgebraicGeometry CategoryTheory Faltings
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group

variable {L : Type u} [Field L] [CharZero L]

set_option diagnostics true in
set_option maxHeartbeats 2000000 in
def FiniteRankJacobianInput.normMap (a : FiniteRankJacobianInput L) :
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    a.source.jacobian.J ⟶ a.target.jacobian.J :=
  a.mapPair.val.2

set_option diagnostics true in
set_option maxHeartbeats 2000000 in
def FiniteRankJacobianInput.pullbackMap (a : FiniteRankJacobianInput L) :
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    a.target.jacobian.J ⟶ a.source.jacobian.J :=
  a.mapPair.val.1

set_option diagnostics true in
set_option maxHeartbeats 2000000 in
theorem FiniteRankJacobianInput.norm_pullback (a : FiniteRankJacobianInput L) :
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.target.jacobian.grpObj
    a.pullbackMap ≫ a.normMap = (𝟙 a.target.jacobian.J) ^ (a.degree : ℤ) :=
  a.mapPair.property

end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.FiniteRankJacobianInput.normMap
#print axioms PaperIIExternal.RelativeNorm.FiniteRankJacobianInput.pullbackMap
#print axioms PaperIIExternal.RelativeNorm.FiniteRankJacobianInput.norm_pullback
