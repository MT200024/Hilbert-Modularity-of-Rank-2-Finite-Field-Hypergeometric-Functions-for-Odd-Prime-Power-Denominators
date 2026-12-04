import PaperIIClean.PaperIReuseJacobian
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! Paper I GroupObjectKernel and idempotent methods: construct the
actual scheme-theoretic norm fibre and restrict commuting endomorphisms.
No assertion of connectedness, abelian representability, rational
idempotent splitting, or existence of the manuscript RM is made. -/
namespace PaperIIClean.Manuscript.PaperIReuse
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
universe u
variable {K : Type u} [Field K]
local notation "S" => Spec (CommRingCat.of K)
local notation "O" => Over S
local notation "pt" => Over.mk (𝟙 S)
variable {J A : CommGrp O} (norm : J ⟶ A)

abbrev normMap : J.X ⟶ A.X := norm.hom.hom.hom

abbrev normOrigin : pt ⟶ A.X := 1

def normFibre : O := pullback (normMap norm) (normOrigin (A := A))

def normFibreInclusion : normFibre norm ⟶ J.X :=
  pullback.fst (normMap norm) (normOrigin (A := A))

def normFibreBase : normFibre norm ⟶ pt :=
  pullback.snd (normMap norm) (normOrigin (A := A))

theorem norm_fibre_condition :
    normFibreInclusion norm ≫ normMap norm = normFibreBase norm ≫ normOrigin :=
  pullback.condition

/-- Scheme-theoretic fibre universal property for actual morphisms over K. -/
theorem norm_fibre_lift_unique (T : O) (j : T ⟶ J.X) (b : T ⟶ pt)
    (hj : j ≫ normMap norm = b ≫ normOrigin) :
    ∃! v : T ⟶ normFibre norm,
      v ≫ normFibreInclusion norm = j ∧ v ≫ normFibreBase norm = b := by
  refine ⟨pullback.lift j b hj, ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩,?_⟩
  intro v hv
  apply pullback.hom_ext
  · exact hv.1.trans (pullback.lift_fst _ _ _).symm
  · exact hv.2.trans (pullback.lift_snd _ _ _).symm

/-- A commuting square preserving zero restricts to the actual norm fibre.
It is the necessary restriction step for descended endomorphisms. -/
def restrictNormEnd (r : J.X ⟶ J.X) (s : A.X ⟶ A.X)
    (hr : r ≫ normMap norm = normMap norm ≫ s)
    (hs : normOrigin (A := A) ≫ s = normOrigin (A := A)) :
    normFibre norm ⟶ normFibre norm :=
  pullback.lift (normFibreInclusion norm ≫ r) (normFibreBase norm) (by
    rw [Category.assoc,hr,← Category.assoc,norm_fibre_condition,Category.assoc,hs])

theorem restrict_norm_end_inclusion (r : J.X ⟶ J.X) (s : A.X ⟶ A.X)
    (hr : r ≫ normMap norm = normMap norm ≫ s)
    (hs : normOrigin (A := A) ≫ s = normOrigin (A := A)) :
    restrictNormEnd norm r s hr hs ≫ normFibreInclusion norm =
      normFibreInclusion norm ≫ r :=
  pullback.lift_fst _ _ _

theorem restrict_norm_end_base (r : J.X ⟶ J.X) (s : A.X ⟶ A.X)
    (hr : r ≫ normMap norm = normMap norm ≫ s)
    (hs : normOrigin (A := A) ≫ s = normOrigin (A := A)) :
    restrictNormEnd norm r s hr hs ≫ normFibreBase norm = normFibreBase norm :=
  pullback.lift_snd _ _ _

theorem restrict_norm_end_comp
    (r t : J.X ⟶ J.X) (s v : A.X ⟶ A.X)
    (hr : r ≫ normMap norm = normMap norm ≫ s)
    (ht : t ≫ normMap norm = normMap norm ≫ v)
    (hs : normOrigin (A := A) ≫ s = normOrigin (A := A))
    (hv : normOrigin (A := A) ≫ v = normOrigin (A := A))
    (hcomp : (r ≫ t) ≫ normMap norm = normMap norm ≫ (s ≫ v))
    (hzero : normOrigin (A := A) ≫ (s ≫ v) = normOrigin (A := A)) :
    restrictNormEnd norm (r ≫ t) (s ≫ v) hcomp hzero =
      restrictNormEnd norm r s hr hs ≫ restrictNormEnd norm t v ht hv := by
  apply pullback.hom_ext
  · change restrictNormEnd norm (r ≫ t) (s ≫ v) hcomp hzero ≫ normFibreInclusion norm =
      (restrictNormEnd norm r s hr hs ≫ restrictNormEnd norm t v ht hv) ≫ normFibreInclusion norm
    simp only [Category.assoc,restrict_norm_end_inclusion,← Category.assoc]
  · change restrictNormEnd norm (r ≫ t) (s ≫ v) hcomp hzero ≫ normFibreBase norm =
      (restrictNormEnd norm r s hr hs ≫ restrictNormEnd norm t v ht hv) ≫ normFibreBase norm
    simp only [Category.assoc,restrict_norm_end_base]

end
end PaperIIClean.Manuscript.PaperIReuse
#print axioms PaperIIClean.Manuscript.PaperIReuse.norm_fibre_lift_unique
#print axioms PaperIIClean.Manuscript.PaperIReuse.restrict_norm_end_comp
