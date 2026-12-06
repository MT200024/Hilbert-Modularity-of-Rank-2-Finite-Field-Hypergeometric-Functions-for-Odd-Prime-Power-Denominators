import PaperIIClean.FinalOrdinary6Integrated
import PaperIIClean.IntegratedPeriod37_39

/-! #6: characterize the ordinary predicate by a surjective map
with a stable kernel, an actual one-dimensional quotient, and all
labelled weights zero. The actual covariant factor and Fontaine
weight function are still separate manuscript correspondence inputs. -/
namespace PaperIIClean.Manuscript.LabelledOrdinary
noncomputable section
variable {E G V I : Type*} [Field E] [Group G]
  [AddCommGroup V] [Module E V]

theorem ordinary_iff_exact_rank_one_quotient
    (rho : Representation E G V) (weights : (G →* Eˣ) → I → ℤ) :
    PaperIIClean.Manuscript.Batch9.Ordinary rho weights ↔
    ∃ (q : V →ₗ[E] E) (psi : G →* Eˣ),
      Function.Surjective q ∧
      (∀ g v, q (rho g v) = (psi g : E) * q v) ∧
      (∀ g v, v ∈ q.ker → rho g v ∈ q.ker) ∧
      Module.finrank E (V ⧸ q.ker) = 1 ∧
      ∀ i, weights psi i = 0 := by
  constructor
  · rintro ⟨q,psi,hq,heq,hw⟩
    refine ⟨q,psi,hq,heq,?_,?_,hw⟩
    · intro g v hv
      change q v = 0 at hv
      change q (rho g v) = 0
      rw [heq,hv,mul_zero]
    · let e := q.quotKerEquivOfSurjective hq
      rw [e.finrank_eq, Module.finrank_self]
  · rintro ⟨q,psi,hq,heq,_,_,hw⟩
    exact ⟨q,psi,hq,heq,hw⟩
end
end PaperIIClean.Manuscript.LabelledOrdinary
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.ordinary_iff_exact_rank_one_quotient
