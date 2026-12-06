import PaperIIClean.IntegratedPeriod37_39
import PaperIIClean.CanonicalFiniteDescent38
import Mathlib.RingTheory.TensorProduct.Basic

/-! #37: construct the completed real multiplication action rather
than supplying an unrelated module over the coefficient completion.
The algebra equivalence from the actual cyclotomic tensor product
to the local field still has to be identified with the named place. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
open scoped TensorProduct
noncomputable section
variable {A F E Y : Type*} [Field A] [Field F] [Field E]
  [CharZero A] [CharZero F] [Algebra F E]
  [AddCommGroup Y] [Module F Y] [Module ℚ Y] [IsScalarTower ℚ F Y]

def completedRMAction (rm : A →ₐ[ℚ] Module.End F Y)
    (c : F ⊗[ℚ] A ≃ₐ[F] E) : E →ₐ[F] Module.End F Y :=
  (AlgHom.liftEquiv ℚ F A (Module.End F Y) rm).comp c.symm.toAlgHom

theorem completedRMAction_on_global (rm : A →ₐ[ℚ] Module.End F Y)
    (c : F ⊗[ℚ] A ≃ₐ[F] E) (a : A) :
    completedRMAction rm c (c (1 ⊗ₜ[ℚ] a)) = rm a := by
  simp [completedRMAction]

def completedRMModule (rm : A →ₐ[ℚ] Module.End F Y)
    (c : F ⊗[ℚ] A ≃ₐ[F] E) : Module E Y :=
  Module.compHom Y (completedRMAction rm c).toRingHom

theorem completedRMScalarTower (rm : A →ₐ[ℚ] Module.End F Y)
    (c : F ⊗[ℚ] A ≃ₐ[F] E) :
    letI := completedRMModule rm c
    IsScalarTower F E Y := by
  letI := completedRMModule rm c
  apply IsScalarTower.of_algebraMap_smul
  intro r y
  change completedRMAction rm c (algebraMap F E r) y = r • y
  rw [AlgHom.commutes]
  rfl

theorem completedRM_period_rank (rm : A →ₐ[ℚ] Module.End F Y)
    (c : F ⊗[ℚ] A ≃ₐ[F] E)
    (hd : 0 < Module.finrank F E) (hy : Module.finrank F Y = Module.finrank F E)
    (L : Type*) [Field L] [Algebra E L] :
    letI := completedRMModule rm c
    Module.finrank E Y = 1 ∧ Module.finrank L (L ⊗[E] Y) = 1 := by
  letI := completedRMModule rm c
  letI := completedRMScalarTower rm c
  exact period_rank_one_all_coefficients (L := L) hd hy

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.completedRMAction
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.completedRMAction_on_global
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.completedRMScalarTower
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.completedRM_period_rank
