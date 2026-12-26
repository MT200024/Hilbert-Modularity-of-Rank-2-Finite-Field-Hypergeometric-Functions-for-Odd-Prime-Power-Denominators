import Mathlib

namespace PaperIIExternal.Prop15
variable {K E R : Type*} [Field K] [Field E] [Algebra K E] [CommRing R]

theorem fractions_of_image (f : R →+* E)
    (base : ∀ k : K, ∃ a, f a = algebraMap K E k) (x : E) :
    x ∈ IntermediateField.adjoin K (Set.range f) ↔
      ∃ a b, f b ≠ 0 ∧ x = f a / f b := by
  let S : IntermediateField K E := {
    carrier := {y | ∃ a b, f b ≠ 0 ∧ y = f a / f b}
    zero_mem' := ⟨0,1,by simp⟩
    one_mem' := ⟨1,1,by simp⟩
    add_mem' := by
      rintro _ _ ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
      exact ⟨a*d+b*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,by
        rw [map_add,map_mul,map_mul,map_mul]; field_simp <;> ring⟩
    neg_mem' := by
      rintro _ ⟨a,b,hb,rfl⟩
      exact ⟨-a,b,hb,by simp [neg_div]⟩
    mul_mem' := by
      rintro _ _ ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
      exact ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,by simp only [map_mul,div_mul_div_comm]⟩
    inv_mem' := by
      rintro _ ⟨a,b,hb,rfl⟩
      by_cases ha : f a = 0
      · exact ⟨0,1,by simp [ha]⟩
      exact ⟨b,a,ha,by simp⟩
    algebraMap_mem' := by
      intro k
      obtain ⟨a,ha⟩ := base k
      exact ⟨a,1,by simp [ha]⟩ }
  constructor
  · have h : IntermediateField.adjoin K (Set.range f) ≤ S := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨a,rfl⟩
      exact ⟨a,1,by simp⟩
    exact fun hx => h hx
  · rintro ⟨a,b,_,rfl⟩
    have hm (c : R) : f c ∈ IntermediateField.adjoin K (Set.range f) :=
      IntermediateField.subset_adjoin K _ ⟨c,rfl⟩
    exact (IntermediateField.adjoin K (Set.range f)).div_mem (hm a) (hm b)
end PaperIIExternal.Prop15
#print axioms PaperIIExternal.Prop15.fractions_of_image
