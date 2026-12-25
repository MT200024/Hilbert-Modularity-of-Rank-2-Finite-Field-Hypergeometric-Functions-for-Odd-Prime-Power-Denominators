import PaperIIClean.NextBoundary38
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Lagrange

/-! Construct the scalar delta identity by polynomial interpolation
at the distinct conjugates of a primitive element. This removes the
trace-dual existence hypothesis in semilinear reconstruction.
Invariant-basis independence and Fontaine comparison remain open. -/
namespace PaperIIClean.Manuscript.FinitePeriod
open scoped BigOperators
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [Fintype (L ≃ₐ[K] L)]
  [DecidableEq (L ≃ₐ[K] L)]

theorem primitive_conjugates_injective (a : L)
    (ha : IntermediateField.adjoin K ({a} : Set L) = ⊤) :
    Function.Injective (fun g : L ≃ₐ[K] L => g a) := by
  intro g h hgh
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ IntermediateField.adjoin K ({a} : Set L) := by
    rw [ha]; trivial
  refine IntermediateField.adjoin_induction K
    (motive := fun y _ => g y = h y) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    have hy' : y = a := Set.mem_singleton_iff.mp hy
    subst y
    exact hgh
  · intro y
    rw [g.commutes, h.commutes]
  · intro x y _ _ hx hy
    rw [map_add,map_add,hx,hy]
  · intro x _ hx
    rw [map_inv₀,map_inv₀,hx]
  · intro x y _ _ hx hy
    rw [map_mul,map_mul,hx,hy]

theorem scalar_delta_coefficients :
    ∃ d : ℕ, ∃ a b : Fin d → L, ∀ g : L ≃ₐ[K] L,
      (∑ i, a i * g (b i)) = if g = 1 then 1 else 0 := by
  classical
  obtain ⟨z,hz⟩ := Field.exists_primitive_element K L
  let P : Polynomial L := Lagrange.interpolate Finset.univ
    (fun g : L ≃ₐ[K] L => g z) (fun g => if g = 1 then 1 else 0)
  have he (g : L ≃ₐ[K] L) : P.eval (g z) = if g = 1 then 1 else 0 := by
    exact Lagrange.eval_interpolate_at_node _
      (primitive_conjugates_injective z hz).injOn (Finset.mem_univ g)
  refine ⟨P.natDegree+1,fun i => P.coeff i,fun i => z^i.val,?_⟩
  intro g
  simp only [map_pow]
  -- use the finite range polynomial evaluation formula, converted to Fin indices
  calc
    (∑ i : Fin (P.natDegree + 1), P.coeff (i : ℕ) * (g z) ^ (i : ℕ)) =
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (g z) ^ i :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => P.coeff i * (g z) ^ i) _
    _ = P.eval (g z) := (Polynomial.eval_eq_sum_range (g z)).symm
    _ = _ := he g

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.primitive_conjugates_injective
#print axioms PaperIIClean.Manuscript.FinitePeriod.scalar_delta_coefficients
