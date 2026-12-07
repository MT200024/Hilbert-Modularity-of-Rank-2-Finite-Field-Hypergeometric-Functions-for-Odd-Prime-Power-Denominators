import PaperIIClean.AssemblyToricThresholds
import PaperIIClean.PrimitiveRMAssembly

/-! Actual pointed Jacobian functoriality for the already constructed
scheme morphisms. The universal property is supplied by Jacobian
representability; the induced map and composition are deductions.
The norm identity, primitive CRT image and rational endomorphism
descent remain separate original obligations. -/
namespace PaperIIClean.Manuscript.ToricAssembly
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
noncomputable section
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K]
variable {C C' C'' : Over (Spec (CommRingCat.of K))}
  {b : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ C}
  {b' : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ C'}
  {b'' : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ C''}
  {J J' J'' : AbelianVarietyData K}

/-- An actual pointed morphism of curves induces a unique group
homomorphism by the Abel map universal property. -/
theorem pointed_jacobian_map_exists
    (A : PointedJacobian C b J) (A' : PointedJacobian C' b' J')
    (f : C ⟶ C') (hf : b ≫ f = b') :
    ∃! h : J.G ⟶ J'.G,
      A.abel ≫ (CommGrp.forget (Over (Spec (CommRingCat.of K)))).map h = f ≫ A'.abel := by
  exact A.universal J' (f ≫ A'.abel) (by
    rw [← Category.assoc, hf, A'.pointed])

def pointedJacobianMap
    (A : PointedJacobian C b J) (A' : PointedJacobian C' b' J')
    (f : C ⟶ C') (hf : b ≫ f = b') : J.G ⟶ J'.G :=
  Classical.choose (pointed_jacobian_map_exists A A' f hf)

theorem pointedJacobianMap_abel
    (A : PointedJacobian C b J) (A' : PointedJacobian C' b' J')
    (f : C ⟶ C') (hf : b ≫ f = b') :
    A.abel ≫ (CommGrp.forget (Over (Spec (CommRingCat.of K)))).map (pointedJacobianMap A A' f hf) =
      f ≫ A'.abel :=
  (Classical.choose_spec (pointed_jacobian_map_exists A A' f hf)).1

theorem pointedJacobianMap_unique
    (A : PointedJacobian C b J) (A' : PointedJacobian C' b' J')
    (f : C ⟶ C') (hf : b ≫ f = b')
    (h : J.G ⟶ J'.G)
    (hh : A.abel ≫ (CommGrp.forget (Over (Spec (CommRingCat.of K)))).map h = f ≫ A'.abel) :
    h = pointedJacobianMap A A' f hf :=
  (Classical.choose_spec (pointed_jacobian_map_exists A A' f hf)).2 h hh

theorem pointedJacobianMap_comp
    (A : PointedJacobian C b J) (A' : PointedJacobian C' b' J')
    (A'' : PointedJacobian C'' b'' J'')
    (f : C ⟶ C') (g : C' ⟶ C'')
    (hf : b ≫ f = b') (hg : b' ≫ g = b'') :
    pointedJacobianMap A A' f hf ≫ pointedJacobianMap A' A'' g hg =
      pointedJacobianMap A A'' (f ≫ g) (by rw [← Category.assoc,hf,hg]) := by
  apply pointedJacobianMap_unique
  rw [Functor.map_comp, ← Category.assoc, pointedJacobianMap_abel A A' f hf,
    Category.assoc, pointedJacobianMap_abel A' A'' g hg, ← Category.assoc]

end
end PaperIIClean.Manuscript.ToricAssembly
#print axioms PaperIIClean.Manuscript.ToricAssembly.pointed_jacobian_map_exists
#print axioms PaperIIClean.Manuscript.ToricAssembly.pointedJacobianMap
#print axioms PaperIIClean.Manuscript.ToricAssembly.pointedJacobianMap_abel
#print axioms PaperIIClean.Manuscript.ToricAssembly.pointedJacobianMap_unique
#print axioms PaperIIClean.Manuscript.ToricAssembly.pointedJacobianMap_comp
