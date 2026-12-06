import PaperIIClean.LabelledOrdinary6

/-! #6: the kernel of the surjective quotient in Ordinary is stable.
The actual labelled representation and Hodge--Tate function are inputs. -/
namespace PaperIIClean.Manuscript.LabelledOrdinary
variable {E G V I : Type*} [Field E] [Group G]
  [AddCommGroup V] [Module E V]

theorem ordinary_iff_stable_kernel (rho : Representation E G V)
    (weights : (G →* Eˣ) → I → ℤ) :
    PaperIIClean.Manuscript.Batch9.Ordinary rho weights ↔
      ∃ (q : V →ₗ[E] E) (psi : G →* Eˣ),
        Function.Surjective q ∧
        (∀ g v, q (rho g v) = (psi g : E)*q v) ∧
        (∀ g v, v ∈ q.ker → rho g v ∈ q.ker) ∧
        ∀ i, weights psi i = 0 := by
  constructor
  · rintro ⟨q,psi,hq,heq,hw⟩
    refine ⟨q,psi,hq,heq,?_,hw⟩
    intro g v hv
    change q v = 0 at hv
    change q (rho g v) = 0
    rw [heq,hv,mul_zero]
  · rintro ⟨q,psi,hq,heq,_,hw⟩
    exact ⟨q,psi,hq,heq,hw⟩
end PaperIIClean.Manuscript.LabelledOrdinary
#print axioms PaperIIClean.Manuscript.LabelledOrdinary.ordinary_iff_stable_kernel
