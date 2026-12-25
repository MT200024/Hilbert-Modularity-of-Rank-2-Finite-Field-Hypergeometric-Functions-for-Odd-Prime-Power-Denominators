import PaperIIClean.CompactLattice24
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.Normed.Group.Constructions

/-! Construct an actual Z_p lattice for continuous actions on Q_p^d.
The finite extension coefficient-field case and the geometric
identification of the residual representation are still open. -/
namespace PaperIIClean.Manuscript.StableLattice
noncomputable section
variable (p : ℕ) [Fact (Nat.Prime p)] (d : ℕ)

def scaledPadicCoordinates (c : ℚ_[p]) :
    (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℚ_[p]) where
  toFun x i := c * (x i : ℚ_[p])
  map_add' x y := by
    ext i
    change c * ((x i + y i : ℤ_[p]) : ℚ_[p]) =
      c * (x i : ℚ_[p]) + c * (y i : ℚ_[p])
    rw [PadicInt.coe_add,mul_add]
  map_smul' a x := by
    ext i
    change c * ((a * x i : ℤ_[p]) : ℚ_[p]) =
      (a : ℚ_[p]) * (c * (x i : ℚ_[p]))
    rw [PadicInt.coe_mul]
    ring

theorem bounded_coordinates_mem_scaled_lattice (n : ℕ)
    (x : Fin d → ℚ_[p]) (hx : ∀ i, ‖x i‖ ≤ (p : ℝ)^n) :
    x ∈ LinearMap.range (scaledPadicCoordinates p d ((p : ℚ_[p])^n)⁻¹) := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  let y : Fin d → ℤ_[p] := fun i => ⟨(p : ℚ_[p])^n * x i, by
    change ‖(p : ℚ_[p])^n * x i‖ ≤ 1
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    exact (inv_mul_le_iff₀ (pow_pos hpR n)).2 (by simpa using hx i)⟩
  refine ⟨y,?_⟩
  ext i
  change ((p : ℚ_[p])^n)⁻¹ * ((p : ℚ_[p])^n * x i) = x i
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp),one_mul]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

theorem actual_padic_stable_lattice
    (rho : Representation ℤ_[p] G (Fin d → ℚ_[p]))
    (S : Finset (Fin d → ℚ_[p]))
    (hc : ∀ x, Continuous (fun g : G => rho g x))
    (hs : Submodule.span ℚ_[p] (S : Set (Fin d → ℚ_[p])) = ⊤) :
    (orbitSpan rho (S : Set (Fin d → ℚ_[p]))).FG ∧
      Submodule.span ℚ_[p] (orbitSpan rho (S : Set (Fin d → ℚ_[p])) :
        Set (Fin d → ℚ_[p])) = ⊤ ∧
      (∀ g x, x ∈ orbitSpan rho (S : Set (Fin d → ℚ_[p])) →
        rho g x ∈ orbitSpan rho (S : Set (Fin d → ℚ_[p]))) := by
  classical
  have hbound : ∀ x : Fin d → ℚ_[p], ∃ C : ℝ, ∀ g : G, ‖rho g x‖ ≤ C := by
    intro x
    obtain ⟨C,hC⟩ := continuous_orbit_closedBall (fun g => rho g x) (hc x) 0
    exact ⟨C,fun g => by simpa [dist_zero_right] using hC g⟩
  choose C hC using hbound
  let M : ℝ := ∑ x ∈ S, max 0 (C x)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M hp
  let B := LinearMap.range (scaledPadicCoordinates p d ((p : ℚ_[p])^n)⁻¹)
  have hB : ∀ g x, x ∈ S → rho g x ∈ B := by
    intro g x hx
    apply bounded_coordinates_mem_scaled_lattice p d n
    intro i
    have hmax : max 0 (C x) ≤ M :=
      Finset.single_le_sum (fun y _ => le_max_left 0 (C y)) hx
    exact (norm_le_pi_norm (rho g x) i).trans
      ((hC x g).trans ((le_max_right 0 (C x)).trans (hmax.trans hn.le)))
  obtain ⟨hfg,hfull⟩ := bounded_orbit_full_rank rho (S : Set (Fin d → ℚ_[p])) B hB hs
  exact ⟨hfg,hfull,orbitSpan_stable rho (S : Set (Fin d → ℚ_[p]))⟩

end
end PaperIIClean.Manuscript.StableLattice
#print axioms PaperIIClean.Manuscript.StableLattice.actual_padic_stable_lattice
