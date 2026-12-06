import PaperIIClean.InvariantBasis38
import Mathlib.RingTheory.Perfectoid.BDeRham

/-! The finite Galois descent dimension statement is expressed on
the actual invariant submodule. Import the real Mathlib BDeRham
definition, but do not assume a Galois action or identify invariants
of that ring without constructing them. -/
namespace PaperIIClean.Manuscript.FinitePeriod
open scoped BigOperators
noncomputable section
variable {K L V : Type*} [Field K] [Field L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [Fintype (L ≃ₐ[K] L)]
  [DecidableEq (L ≃ₐ[K] L)] [AddCommGroup V] [Module K V]
  [Module L V] [IsScalarTower K L V]

def semilinearFixedSubmodule
    (act : (L ≃ₐ[K] L) → V →+ V)
    (hsmul : ∀ g (a : L) v, act g (a • v) = g a • act g v) :
    Submodule K V where
  carrier := {v | ∀ g, act g v = v}
  zero_mem' := by intro g; exact map_zero _
  add_mem' hx hy := by intro g; rw [map_add,hx g,hy g]
  smul_mem' a v hv := by
    intro g
    rw [← IsScalarTower.algebraMap_smul L a v,hsmul,g.commutes,hv g]

theorem invariant_rank_eq_card {ι : Type*} [Fintype ι]
    (act : (L ≃ₐ[K] L) → V →+ V)
    (hsmul : ∀ g (a : L) v, act g (a • v) = g a • act g v)
    (b : Module.Basis ι L V) (hb : ∀ g i, act g (b i) = b i) :
    Nonempty ((ι → K) ≃ₗ[K] semilinearFixedSubmodule act hsmul) := by
  classical
  let f : (ι → K) →ₗ[K] semilinearFixedSubmodule act hsmul :=
    { toFun := fun c => ⟨∑ i, (c i) • b i, by
        intro g
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← IsScalarTower.algebraMap_smul L (c i) (b i),hsmul,g.commutes,hb]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
        rfl
      map_smul' := by
        intro a x
        apply Subtype.ext
        change (∑ i, (a * x i) • b i) = a • (∑ i, x i • b i)
        rw [Finset.smul_sum]
        simp only [mul_smul] }
  have hf : Function.Injective f := by
    intro x y h
    have he : (∑ i, algebraMap K L (x i) • b i) =
        ∑ i, algebraMap K L (y i) • b i := by
      have hh := congrArg Subtype.val h
      change (∑ i, (x i) • b i) = ∑ i, (y i) • b i at hh
      simpa only [IsScalarTower.algebraMap_smul] using hh
    funext i
    have hi := congrArg (fun w : V => b.repr w i) he
    rw [b.repr_sum_self,b.repr_sum_self] at hi
    exact (algebraMap K L).injective hi
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨c,hc⟩ := invariant_basis_coordinates_descend act hsmul b hb v.val v.property
    refine ⟨c,Subtype.ext ?_⟩
    change (∑ i, (c i) • b i) = v.val
    simpa only [IsScalarTower.algebraMap_smul] using hc.symm
  exact ⟨LinearEquiv.ofBijective f ⟨hf,hs⟩⟩

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.invariant_rank_eq_card
