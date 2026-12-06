import PaperIIClean.IntegratedPurity19
import PaperIIClean.ProjectorPairing23

/-! #19: the parallel exponent deduction from Dirichlet's unit
logarithm span. #23: transport nondegeneracy and the multiplier of
the actual eigenspace pairing to its rank-two coordinates. -/
namespace PaperIIClean.Manuscript.PurityObstruction
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem parallel_exponents_of_unit_log_span
    (logs : Set (I → ℝ)) (n : I → ℤ)
    (hspan : ∀ i j : I, Pi.single i (1 : ℝ) - Pi.single j 1 ∈
      Submodule.span ℝ logs)
    (horth : ∀ x ∈ logs, ∑ i, (n i : ℝ)*x i = 0) :
    ∀ i j, n i = n j := by
  let f : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, (n i : ℝ)*x i
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        change (∑ i, (n i : ℝ)*(a*x i)) = a*(∑ i, (n i : ℝ)*x i)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  have hle : Submodule.span ℝ logs ≤ f.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    exact horth x hx
  intro i j
  have h := hle (hspan i j)
  change f (Pi.single i 1 - Pi.single j 1) = 0 at h
  rw [map_sub] at h
  have hf (i : I) : f (Pi.single i 1) = (n i : ℝ) := by
    change (∑ j, (n j : ℝ)*(Pi.single (M := fun _ : I => ℝ) i (1 : ℝ)) j) = (n i : ℝ)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [hf i,hf j,sub_eq_zero] at h
  exact_mod_cast h

end
end PaperIIClean.Manuscript.PurityObstruction

namespace PaperIIClean.Manuscript.BDet
noncomputable section
variable {E G V : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V]

def pullbackLabelledPairing (B : V →ₗ[E] V →ₗ[E] E)
    (i : (E × E) →ₗ[E] V) : (E × E) →ₗ[E] (E × E) →ₗ[E] E where
  toFun x := (B (i x)).comp i
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change B (i (x + y)) (i z) = B (i x) (i z) + B (i y) (i z)
    simp only [map_add, LinearMap.add_apply]
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro z
    change B (i (a • x)) (i z) = a • B (i x) (i z)
    simp only [map_smul, LinearMap.smul_apply]

theorem labelled_determinant_from_ambient_eigenspaces
    {I : Type*} [Fintype I]
    (B : V →ₗ[E] V →ₗ[E] E)
    (hAlt : ∀ x, B x x = 0)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (T : Module.End E V) (hT : ∀ x y, B (T x) y = B x (T y))
    (S : I → Submodule E V) (e : I → E) (he : Function.Injective e)
    (hEig : ∀ j x, x ∈ S j → T x = e j • x)
    (hspan : ∀ y : V, ∃ v : I → V, (∀ j, v j ∈ S j) ∧ (∑ j, v j) = y)
    (j : I) (i : (E × E) →ₗ[E] V) (hi : Function.Injective i)
    (hr : i.range = S j)
    (rho : Representation E G (E × E)) (ambient : Representation E G V)
    (hact : ∀ g x, i (rho g x) = ambient g (i x))
    (eps : G →* E)
    (hmult : ∀ g x y, B (ambient g x) (ambient g y) = eps g * B x y) :
    ∀ g, Module18.coordDet (rho g) = eps g := by
  let C := pullbackLabelledPairing B i
  have hC : ∀ x, C x x = 0 := fun x => hAlt (i x)
  have hndC : ∀ x, (∀ y, C x y = 0) → x = 0 := by
    intro x hx
    apply hi
    rw [map_zero]
    apply Module15.eigenspace_pairing_nondegenerate B T hT hnd S e he hEig hspan j (i x)
    · rw [← hr]; exact ⟨x,rfl⟩
    · intro y hy
      rw [← hr] at hy
      obtain ⟨z,rfl⟩ := hy
      exact hx z
  intro g
  have hCmult : ∀ x y, C (rho g x) (rho g y) = eps g * C x y := by
    intro x y
    change B (i (rho g x)) (i (rho g y)) = eps g * B (i x) (i y)
    rw [hact,hact,hmult]
  have hm := determinant_of_alternating_pairing C hC hndC
    ((rho g (1,0)).1) ((rho g (0,1)).1)
    ((rho g (1,0)).2) ((rho g (0,1)).2) (eps g) (by
      intro x y
      rw [← Module18.linear_action_coordinates (rho g) x,
        ← Module18.linear_action_coordinates (rho g) y]
      exact hCmult x y)
  simpa [Module18.coordDet, Module8.columnDet, mul_comm] using hm

end
end PaperIIClean.Manuscript.BDet
#print axioms PaperIIClean.Manuscript.PurityObstruction.parallel_exponents_of_unit_log_span
#print axioms PaperIIClean.Manuscript.BDet.labelled_determinant_from_ambient_eigenspaces
