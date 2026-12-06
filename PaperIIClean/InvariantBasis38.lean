import PaperIIClean.GaloisDescent38
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! General finite Galois semilinear descent: produce an L-basis of
fixed vectors from the proved scalar delta identity. For an invariant
vector its coordinates in any finite fixed basis descend to K.
Fontaine period rings and the geometric Raynaud quotient are not
constructed by this module. -/
namespace PaperIIClean.Manuscript.FinitePeriod
open scoped BigOperators
noncomputable section
variable {K L V : Type*} [Field K] [Field L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [Fintype (L ≃ₐ[K] L)]
  [DecidableEq (L ≃ₐ[K] L)] [AddCommGroup V] [Module L V]

theorem semilinear_fixed_vectors_span
    (act : (L ≃ₐ[K] L) → V →+ V)
    (hone : ∀ v, act 1 v = v)
    (hmul : ∀ g h v, act g (act h v) = act (g*h) v)
    (hsmul : ∀ g (a : L) v, act g (a • v) = g a • act g v) :
    Submodule.span L {v : V | ∀ g, act g v = v} = ⊤ := by
  obtain ⟨d,a,b,hab⟩ := scalar_delta_coefficients (K := K) (L := L)
  apply top_unique
  intro v _
  have hv := semilinear_reconstruct act hone hsmul a b hab v
  rw [← hv]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  intro g
  exact semilinearOrbitSum_fixed act hmul (b i • v) g

theorem semilinear_invariant_basis_exists
    (act : (L ≃ₐ[K] L) → V →+ V)
    (hone : ∀ v, act 1 v = v)
    (hmul : ∀ g h v, act g (act h v) = act (g*h) v)
    (hsmul : ∀ g (a : L) v, act g (a • v) = g a • act g v) :
    ∃ s : Set V, ∃ b : Module.Basis s L V, ∀ g i, act g (b i) = b i := by
  have hs := semilinear_fixed_vectors_span act hone hmul hsmul
  have htop : ⊤ ≤ Submodule.span L {v : V | ∀ g, act g v = v} := hs.ge
  let b := Module.Basis.ofSpan htop
  refine ⟨_,b,?_⟩
  intro g i
  exact Module.Basis.ofSpan_subset htop ⟨i,rfl⟩ g

theorem invariant_basis_coordinates_descend {ι : Type*} [Fintype ι]
    (act : (L ≃ₐ[K] L) → V →+ V)
    (hsmul : ∀ g (a : L) v, act g (a • v) = g a • act g v)
    (b : Module.Basis ι L V) (hb : ∀ g i, act g (b i) = b i)
    (v : V) (hv : ∀ g, act g v = v) :
    ∃ c : ι → K, v = ∑ i, algebraMap K L (c i) • b i := by
  classical
  have hfix (g : L ≃ₐ[K] L) (i : ι) : g (b.repr v i) = b.repr v i := by
    have hs : (∑ j, g (b.repr v j) • b j) = v := by
      calc
        (∑ j, g (b.repr v j) • b j) =
            act g (∑ j, b.repr v j • b j) := by
              rw [map_sum]
              simp only [hsmul,hb]
        _ = v := by rw [b.sum_repr,hv]
    have h := congrArg (fun w : V => b.repr w i) hs
    rw [b.repr_sum_self] at h
    exact h
  have hc : ∀ i, ∃ c : K, algebraMap K L c = b.repr v i := by
    intro i
    exact (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L)
      (b.repr v i)).mpr (fun g => hfix g i)
  choose c hc using hc
  refine ⟨c,?_⟩
  simp only [hc]
  exact (b.sum_repr v).symm

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.semilinear_fixed_vectors_span
#print axioms PaperIIClean.Manuscript.FinitePeriod.semilinear_invariant_basis_exists
#print axioms PaperIIClean.Manuscript.FinitePeriod.invariant_basis_coordinates_descend
