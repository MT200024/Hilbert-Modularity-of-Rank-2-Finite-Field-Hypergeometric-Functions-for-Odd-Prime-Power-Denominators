import PaperIIClean.ActualBoundary38

/-! A semilinear averaging construction on an actual finite Galois
group. Orbit sums are invariant even without dividing by the group
order. A trace-dual coefficient identity gives a reconstruction
formula; existence of those coefficients, descent of linear
independence and Fontaine comparison remain separate obligations. -/
namespace PaperIIClean.Manuscript.FinitePeriod
open scoped BigOperators
noncomputable section
variable {K L V : Type*} [Field K] [Field L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [Fintype (L ≃ₐ[K] L)] [DecidableEq (L ≃ₐ[K] L)]
  [AddCommGroup V] [Module L V]

def semilinearOrbitSum (act : (L ≃ₐ[K] L) → V →+ V) (v : V) : V :=
  ∑ g : L ≃ₐ[K] L, act g v

theorem semilinearOrbitSum_fixed (act : (L ≃ₐ[K] L) → V →+ V)
    (hmul : ∀ g h v, act g (act h v) = act (g*h) v)
    (v : V) (s : L ≃ₐ[K] L) :
    act s (semilinearOrbitSum act v) = semilinearOrbitSum act v := by
  unfold semilinearOrbitSum
  rw [map_sum]
  simp only [hmul]
  exact Fintype.sum_equiv (Equiv.mulLeft s)
    (fun g => act (s*g) v) (fun g => act g v) (fun _ => rfl)

/-- If the scalar trace-dual identity is furnished, the orbit sums
reconstruct every vector. This is the spanning step of descent,
not a proof that the trace-dual coefficients exist. -/
theorem semilinear_reconstruct {ι : Type*} [Fintype ι]
    (act : (L ≃ₐ[K] L) → V →+ V)
    (hone : ∀ v, act 1 v = v)
    (hsmul : ∀ g (a : L) v, act g (a • v) = g a • act g v)
    (a b : ι → L)
    (hdual : ∀ g : L ≃ₐ[K] L,
      (∑ i, a i * g (b i)) = if g = 1 then 1 else 0)
    (v : V) :
    (∑ i, a i • semilinearOrbitSum act (b i • v)) = v := by
  classical
  simp only [semilinearOrbitSum, hsmul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hdual]
  rw [Finset.sum_eq_single (1 : L ≃ₐ[K] L)]
  · simp [hone]
  · intro g _ hg
    simp [hg]
  · simp

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.semilinearOrbitSum
#print axioms PaperIIClean.Manuscript.FinitePeriod.semilinearOrbitSum_fixed
#print axioms PaperIIClean.Manuscript.FinitePeriod.semilinear_reconstruct
