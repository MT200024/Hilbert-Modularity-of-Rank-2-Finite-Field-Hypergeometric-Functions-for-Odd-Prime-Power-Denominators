import PaperIIClean.TrackDAutomorphic48
import PaperIIClean.LiftingDeductions45

/-! Construct the twist as an actual representation on the same
coefficient module, and transport its intertwiner. The Hecke
character and its attached Galois representation remain inputs
to be verified against the cited reciprocity and twisting theorem. -/
namespace PaperIIClean.Manuscript.AutomorphicTwist
noncomputable section
variable {E G V W : Type*} [Field E] [Group G]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

def representationTwist (rho : Representation E G V) (chi : G →* Eˣ) :
    Representation E G V where
  toFun g := (chi g : E) • rho g
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change ((chi (g*h) : E) • rho (g*h)) x =
      ((chi g : E) • rho g) (((chi h : E) • rho h) x)
    rw [map_mul chi, map_mul rho]
    change ((chi g : E) * (chi h : E)) • (rho g (rho h x)) =
      (chi g : E) • rho g ((chi h : E) • rho h x)
    rw [map_smul, smul_smul]

theorem representationTwist_intertwines
    (rho : Representation E G V) (tau : Representation E G W)
    (e : W ≃ₗ[E] V) (he : ∀ g x, rho g (e x) = e (tau g x))
    (chi : G →* Eˣ) :
    ∀ g x, representationTwist rho chi g (e x) =
      e (representationTwist tau chi g x) := by
  intro g x
  change (chi g : E) • rho g (e x) = e ((chi g : E) • tau g x)
  rw [he,map_smul]

end
end PaperIIClean.Manuscript.AutomorphicTwist
#print axioms PaperIIClean.Manuscript.AutomorphicTwist.representationTwist
#print axioms PaperIIClean.Manuscript.AutomorphicTwist.representationTwist_intertwines
