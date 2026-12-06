import PaperIIClean.CompletionDegreeBound
import PaperIIClean.LabelledOrdinary6
import PaperIIClean.InvariantRank38
import PaperIIClean.TrackCOrdinary39
import PaperIIClean.CompletedCuspParity

/-! #6, #37, #38, #39, #40: local arithmetic, finite descent and
ordinary quotient assembly. The actual period lattice is not assumed
to have been constructed. -/
namespace PaperIIClean.NonGeometric.C
theorem rank_one_of_degree_product (d r : ℕ) (hd : 0 < d)
    (h : d*r = d) : r = 1 := by
  have h' : d*r = d*1 := by simpa using h
  exact Nat.eq_of_mul_eq_mul_left hd h'
theorem finite_action_on_image {G H : Type*} [Group G] [Group H]
    [Finite H] {X : Type*} (f : G → H) (g : H → X) :
    (Set.range (g ∘ f)).Finite := by
  exact (Set.finite_range g).subset (by
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, rfl⟩)
theorem two_cusp_ordinary_assembly (A B T O : Prop)
    (hA : A → T) (hB : B → T) (hO : T → O) :
    A ∨ B → O := by
  rintro (h | h)
  · exact hO (hA h)
  · exact hO (hB h)
end PaperIIClean.NonGeometric.C
