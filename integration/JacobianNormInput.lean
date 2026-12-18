import JacobianNormYoneda

/-! Use explicit dependent records instead of specializing a curried
function whose inferred type repeats the concrete glued schemes. -/
open AlgebraicGeometry CategoryTheory Faltings
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group

structure PointedJacobianInput (L : Type u) [Field L] where
  curve : Scheme.{u}
  structuralMap : curve ⟶ Spec (.of L)
  smoothCurve : IsSmoothProjectiveCurve L structuralMap
  jacobian : letI := smoothCurve; Jacobian L structuralMap
  point : Spec (.of L) ⟶ curve
  point_eq : point ≫ structuralMap = 𝟙 _

structure FiniteRankJacobianInput (L : Type u) [Field L] where
  source : PointedJacobianInput L
  target : PointedJacobianInput L
  morphism : source.curve ⟶ target.curve
  over_base : morphism ≫ target.structuralMap = source.structuralMap
  degree : ℕ
  degree_rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank morphism degree
  positive : 0 < degree

set_option diagnostics true in
set_option maxHeartbeats 2000000 in
def FiniteRankJacobianInput.mapPair {L : Type u} [Field L] [CharZero L]
    (a : FiniteRankJacobianInput L) :=
  @jacobianNormPullbackPair L (inferInstance : Field L)
    a.source.curve a.target.curve
    a.source.structuralMap a.target.structuralMap
    a.source.smoothCurve a.target.smoothCurve
    a.source.jacobian a.target.jacobian a.source.point a.source.point_eq
    (inferInstance : CharZero L)
    a.morphism a.over_base a.degree a.degree_rank a.positive
    a.target.point a.target.point_eq

end
end PaperIIExternal.RelativeNorm

#print axioms PaperIIExternal.RelativeNorm.PointedJacobianInput
#print axioms PaperIIExternal.RelativeNorm.FiniteRankJacobianInput
#print axioms PaperIIExternal.RelativeNorm.FiniteRankJacobianInput.mapPair
