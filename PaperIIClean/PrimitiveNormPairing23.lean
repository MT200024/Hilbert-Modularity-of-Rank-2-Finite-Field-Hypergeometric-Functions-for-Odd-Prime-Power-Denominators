import PaperIIClean.ActualPolarizationComparison

/-! The orthogonal norm kernel carries the nondegenerate restriction
of the ambient polarization. Use the very same norm and pullback maps
and their degree identity. The geometric adjunction, identification
of the primitive factor and Tate comparison are still required. -/
namespace PaperIIClean.Manuscript.BDet
variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W]

theorem norm_kernel_pairing_nondegenerate
    (B : V →ₗ[E] V →ₗ[E] E) (C : W →ₗ[E] W →ₗ[E] E)
    (pull : W →ₗ[E] V) (push : V →ₗ[E] W)
    (c : E) (hc : c ≠ 0)
    (hdegree : ∀ w, push (pull w) = c • w)
    (hadj : ∀ x w, B x (pull w) = C (push x) w)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (x : V) (hx : push x = 0)
    (horth : ∀ y, push y = 0 → B x y = 0) : x = 0 := by
  apply hnd x
  intro y
  have hz : push (c • y - pull (push y)) = 0 := by
    rw [map_sub, map_smul, hdegree, sub_self]
  have h := horth _ hz
  rw [map_sub, map_smul, hadj, hx, map_zero, LinearMap.zero_apply,
    sub_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

end PaperIIClean.Manuscript.BDet
#print axioms PaperIIClean.Manuscript.BDet.norm_kernel_pairing_nondegenerate
