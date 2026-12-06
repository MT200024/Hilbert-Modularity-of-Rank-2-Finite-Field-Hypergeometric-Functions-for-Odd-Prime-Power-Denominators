import PaperIIClean.ParallelRank37
import PaperIIClean.ParallelOrdinary39
import PaperIIClean.ParallelDescent38
import PaperIIClean.FinalOrdinary6Integrated

/-! #37/#39: calculate rank of the same descended quotient from
its rational dimension and completed coefficient-field degree, and
use that rank in the ordinary construction. The scalar tower and
actual comparison must come from algebraic RM and Raynaud. -/
namespace PaperIIClean.Manuscript.LabelledOrdinary
open PaperIIClean.Manuscript.RaynaudPeriod
open scoped TensorProduct
noncomputable section
variable {F E K R G V Q : Type*} [Field F] [Field E] [Field K] [Field R]
  [Algebra F E] [Algebra R F] [Group G] [Group Q] [Finite Q]
  [AddCommGroup V] [Module F V]

-- Restrict scalars on the specific period quotient, with F explicit.
-- Do not register a generic instance whose intermediate field cannot be inferred.

theorem rank_and_ordinary_of_same_period
    (rho : Representation F G V) (H : Subgroup G) (chi : G →* F)
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hdiff : ∀ h ∈ H, ∀ v, rho h v - v ∈
      Module13.characterSubspace (fun g => rho g) (H : Set G) chi)
    (hd : 0 < Module.finrank R F)
    (hy : let Y := V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi
          letI := Module.restrictScalars R F Y
          Module.finrank R Y = Module.finrank R F)
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hker : ∀ g, pi g = 1 → g ∈ H)
    (weights : (G →* Eˣ) → (K →+* E) → ℤ)
    (hHT : ∀ c : G →* Eˣ, (Set.range c).Finite →
      ∀ t, weights c t = 0) :
    Module.finrank F (V ⧸ Module13.characterSubspace
      (fun g => rho g) (H : Set G) chi) = 1 ∧
    Module.finrank E (E ⊗[F] (V ⧸ Module13.characterSubspace
      (fun g => rho g) (H : Set G) chi)) = 1 ∧
    LabelledDO (baseChangedRepresentation (E := E) rho) weights := by
  let Y := V ⧸ Module13.characterSubspace (fun g => rho g) (H : Set G) chi
  letI : Module R Y := Module.restrictScalars R F Y
  letI : IsScalarTower R F Y := IsScalarTower.restrictScalars R F Y
  have hy' : Module.finrank R Y = Module.finrank R F := hy
  obtain ⟨hr,hE⟩ := period_rank_one_all_coefficients
    (F := R) (E := F) (L := E) (Y := Y) hd hy'
  exact ⟨hr,hE,ordinary_from_canonical_descended_quotient
    rho H chi hnormal hdiff hr pi hp hker weights hHT⟩

/-- #6: the coefficient-field embedding is used explicitly to
define the algebra structure of the scalar extension, separate from
the local base-field embeddings indexing the weights. -/
def ordinaryAtCoefficientEmbedding (emb : F →+* E)
    (rho : Representation F G V) (weights : (G →* Eˣ) → (K →+* E) → ℤ) : Prop :=
  letI := emb.toAlgebra
  LabelledDO (baseChangedRepresentation (E := E) rho) weights

end
end PaperIIClean.Manuscript.LabelledOrdinary
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.rank_and_ordinary_of_same_period
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.ordinaryAtCoefficientEmbedding
