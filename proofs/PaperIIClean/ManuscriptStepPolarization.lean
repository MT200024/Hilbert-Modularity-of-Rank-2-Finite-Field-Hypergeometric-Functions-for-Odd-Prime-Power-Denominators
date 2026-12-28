import PaperIIClean.ActualPolarizationComparison

/-! #23. Derive the two invariance hypotheses directly from the degree
and trace equations, over any coefficient field. -/
namespace PaperIIClean.Manuscript.BDet
noncomputable section
variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W]

theorem selfadjoint_of_quadratic_transfer
    (B : V →ₗ[E] V →ₗ[E] E) (C : W →ₗ[E] W →ₗ[E] E)
    (sigma sigInv iota : Module.End E V)
    (pull : W →ₗ[E] V) (push : V →ₗ[E] W)
    (hp : ∀ x y, C (push x) y = B x (pull y))
    (hq : ∀ x y, B (pull x) y = C x (push y))
    (hAdj : ∀ x y, B (sigma x) y = B x (sigInv y))
    (hConj : ∀ x, sigInv x = iota (sigma (iota x)))
    (deg : ∀ x, push (pull x) = (2 : E) • x)
    (tr : ∀ x, pull (push x) = x + iota x) :
    ∀ x y, C (push (sigma (pull x))) y =
      C x (push (sigma (pull y))) := by
  have hInv : ∀ x, iota (pull x) = pull x := by
    intro x
    have h := tr (pull x)
    rw [deg, map_smul, two_smul] at h
    exact add_left_cancel h.symm
  have hPush : ∀ x, push (iota x) = push x := by
    intro x
    have h := deg (push x)
    rw [tr, map_add, two_smul] at h
    exact add_left_cancel h
  exact quotient_deck_correspondence_selfadjoint B C sigma sigInv iota pull push hp hq hAdj hConj hInv hPush

end
end PaperIIClean.Manuscript.BDet
