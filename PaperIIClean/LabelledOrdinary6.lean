import PaperIIClean.Batch9Candidates
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Actual scalar extension of an equivariant quotient and its split
exact sequence. The labelled weight datum is an explicit comparison
input, not a constructed Fontaine Hodge--Tate theory. -/
namespace PaperIIClean.Manuscript.LabelledOrdinary
open scoped TensorProduct
noncomputable section
variable {F E K G V Y : Type*} [Field F] [Field E] [Field K]
  [Algebra F E] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y]

def baseChangedRepresentation (rho : Representation F G V) :
    Representation E G (E ⊗[F] V) where
  toFun g := (rho g).baseChange E
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearMap.baseChange_mul]

theorem baseChanged_quotient_split (q : V →ₗ[F] Y) (s : Y →ₗ[F] V)
    (hs : q.comp s = LinearMap.id) :
    (q.baseChange E).comp (s.baseChange E) = LinearMap.id ∧
      Function.Surjective (q.baseChange E) := by
  have h : (q.baseChange E).comp (s.baseChange E) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hs, LinearMap.baseChange_id]
  refine ⟨h, fun y => ⟨s.baseChange E y, ?_⟩⟩
  exact LinearMap.congr_fun h y

theorem baseChanged_quotient_equivariant (rho : Representation F G V)
    (rY : Representation F G Y) (q : V →ₗ[F] Y)
    (hq : ∀ g v, q (rho g v) = rY g (q v)) :
    ∀ g v, q.baseChange E (baseChangedRepresentation (E := E) rho g v) =
      baseChangedRepresentation (E := E) rY g (q.baseChange E v) := by
  intro g v
  have h : q.comp (rho g) = (rY g).comp q := LinearMap.ext (hq g)
  have hh := congrArg (LinearMap.baseChange E) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hh
  exact LinearMap.congr_fun hh v

/-- The coefficient embedding is the algebra structure of the scalar
extension; the indexing embeddings of the local base field are distinct.
The weight function must be identified with the actual HT comparison. -/
def LabelledDO (rho : Representation E G (E ⊗[F] V))
    (weights : (G →* Eˣ) → (K →+* E) → ℤ) : Prop :=
  PaperIIClean.Manuscript.Batch9.Ordinary rho weights

theorem labelled_quotient_rank_and_exactness
    (rho : Representation F G V) (rY : Representation F G Y)
    (q : V →ₗ[F] Y) (s : Y →ₗ[F] V) (hs : q.comp s = LinearMap.id)
    (hq : ∀ g v, q (rho g v) = rY g (q v))
    (hr : Module.finrank F Y = 1) :
    Module.finrank E (E ⊗[F] Y) = 1 ∧
    Function.Surjective (q.baseChange E) ∧
    (∀ g v, v ∈ (q.baseChange E).ker →
      baseChangedRepresentation (E := E) rho g v ∈ (q.baseChange E).ker) := by
  refine ⟨by rw [Module.finrank_baseChange, hr],
    (baseChanged_quotient_split (E := E) q s hs).2, ?_⟩
  intro g v hv
  change q.baseChange E v = 0 at hv
  change q.baseChange E (baseChangedRepresentation (E := E) rho g v) = 0
  rw [baseChanged_quotient_equivariant rho rY q hq, hv, map_zero]

end
end PaperIIClean.Manuscript.LabelledOrdinary
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.baseChangedRepresentation
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.baseChanged_quotient_split
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.baseChanged_quotient_equivariant
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.LabelledDO
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.labelled_quotient_rank_and_exactness
