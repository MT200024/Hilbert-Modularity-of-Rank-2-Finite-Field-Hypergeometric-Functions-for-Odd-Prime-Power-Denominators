import PaperIIClean.CertificationPurityPairing19_23

/-! #17/#23: derive self-adjointness of the quotient correspondence
q_* sigma q^* from the actual pullback/pushforward adjunction and
the deck involution identities. The adjunction and canonical
polarizations of the geometric Jacobians remain literature inputs. -/
namespace PaperIIClean.Manuscript.BDet
noncomputable section
variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W]

theorem quotient_deck_correspondence_selfadjoint
    (B : V →ₗ[E] V →ₗ[E] E) (C : W →ₗ[E] W →ₗ[E] E)
    (sigma sigInv iota : Module.End E V)
    (pull : W →ₗ[E] V) (push : V →ₗ[E] W)
    (hp : ∀ x y, C (push x) y = B x (pull y))
    (hq : ∀ x y, B (pull x) y = C x (push y))
    (hAdj : ∀ x y, B (sigma x) y = B x (sigInv y))
    (hConj : ∀ x, sigInv x = iota (sigma (iota x)))
    (hInv : ∀ x, iota (pull x) = pull x)
    (hPush : ∀ x, push (iota x) = push x) :
    ∀ x y, C (push (sigma (pull x))) y =
      C x (push (sigma (pull y))) := by
  intro x y
  rw [hp, hAdj, hq, hConj, hInv, hPush]

theorem deck_sum_selfadjoint
    (B : V →ₗ[E] V →ₗ[E] E) (sigma sigInv : Module.End E V)
    (h1 : ∀ x y, B (sigma x) y = B x (sigInv y))
    (h2 : ∀ x y, B (sigInv x) y = B x (sigma y)) :
    ∀ x y, B ((sigma+sigInv) x) y = B x ((sigma+sigInv) y) := by
  intro x y
  simp only [LinearMap.add_apply,map_add,h1,h2,add_comm]

end
end PaperIIClean.Manuscript.BDet
#print axioms PaperIIClean.Manuscript.BDet.quotient_deck_correspondence_selfadjoint
#print axioms PaperIIClean.Manuscript.BDet.deck_sum_selfadjoint
