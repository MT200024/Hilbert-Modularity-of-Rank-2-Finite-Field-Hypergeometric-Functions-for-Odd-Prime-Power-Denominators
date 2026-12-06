import PaperIIClean.SevenCompletion37
import PaperIIClean.ParallelRank37

/-! #36/#37: the global RM ring homomorphism on the very same
intrinsic Raynaud quotient extends to the actual named completion.
No independent coefficient module is assumed. Geometric primitive
Jacobian, actual rational RM and uniformization remain the inputs. -/
namespace PaperIIClean.Manuscript.RaynaudPeriod
open NumberField IsDedekindDomain
open PaperIIClean.Manuscript.LocalDegree
open scoped TensorProduct
noncomputable section
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
variable {A : Type*} [Field A] [NumberField A]
variable (w : HeightOneSpectrum (𝓞 A)) (p : Nat.Primes)
variable [w.asIdeal.LiesOver (Ideal.span ({(p.1 : ℤ)} : Set ℤ))]
local notation "C" => w.adicCompletion A
local instance : Algebra ℚ_[p.1] C := (Module38.padicEmbedding w p).toAlgebra
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ_[p.1] V]
variable (rho : Representation ℚ_[p.1] G V) (H : Subgroup G) (chi : G →* ℚ_[p.1])
local notation "Y" => V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi

def descendedGlobalRMAlgebra
    (rm : A →+* Module.End ℚ_[p.1] V)
    (hc : ∀ a g v, rho g (rm a v) = rm a (rho g v)) :
    letI : Module ℚ Y := Module.restrictScalars ℚ ℚ_[p.1] Y
    letI : IsScalarTower ℚ ℚ_[p.1] Y := IsScalarTower.restrictScalars ℚ ℚ_[p.1] Y
    A →ₐ[ℚ] Module.End ℚ_[p.1] Y := by
  letI : Module ℚ Y := Module.restrictScalars ℚ ℚ_[p.1] Y
  letI : IsScalarTower ℚ ℚ_[p.1] Y := IsScalarTower.restrictScalars ℚ ℚ_[p.1] Y
  exact { Focus36.descendedRM rho H chi rm hc with
    commutes' := RingHom.map_rat_algebraMap (Focus36.descendedRM rho H chi rm hc) }

def actualCompletedPeriodModule
    (rm : A →+* Module.End ℚ_[p.1] V)
    (hc : ∀ a g v, rho g (rm a v) = rm a (rho g v))
    (hd : Module.finrank ℚ_[p.1] C = Module.finrank ℚ A) :
    Module C Y := by
  letI : Module ℚ Y := Module.restrictScalars ℚ ℚ_[p.1] Y
  letI : IsScalarTower ℚ ℚ_[p.1] Y := IsScalarTower.restrictScalars ℚ ℚ_[p.1] Y
  exact completedRMModule (descendedGlobalRMAlgebra p rho H chi rm hc)
    (actualPadicTensorEquiv w p hd)

theorem actual_completed_period_rank
    (rm : A →+* Module.End ℚ_[p.1] V)
    (hc : ∀ a g v, rho g (rm a v) = rm a (rho g v))
    (hd : Module.finrank ℚ_[p.1] C = Module.finrank ℚ A)
    (hy : Module.finrank ℚ_[p.1] Y = Module.finrank ℚ A)
    (T : Type*) [Field T] [Algebra C T] :
    letI := actualCompletedPeriodModule w p rho H chi rm hc hd
    Module.finrank C Y = 1 ∧ Module.finrank T (T ⊗[C] Y) = 1 := by
  letI : Module ℚ Y := Module.restrictScalars ℚ ℚ_[p.1] Y
  letI : IsScalarTower ℚ ℚ_[p.1] Y := IsScalarTower.restrictScalars ℚ ℚ_[p.1] Y
  exact completedRM_period_rank (descendedGlobalRMAlgebra p rho H chi rm hc)
    (actualPadicTensorEquiv w p hd) (by rw [hd]; exact Module.finrank_pos)
    (hy.trans hd.symm) T

end
end PaperIIClean.Manuscript.RaynaudPeriod
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.actualCompletedPeriodModule
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.actual_completed_period_rank
