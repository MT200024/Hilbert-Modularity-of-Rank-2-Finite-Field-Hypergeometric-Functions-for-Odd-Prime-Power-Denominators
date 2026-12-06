import PaperIIClean.ActualFontaineComparison

/-! #38: reduce the fixed-ring theorem for the actual BDeRham
localization to the graded-piece input, rather than assuming the
entire fixed-ring identity. The t-adic filtration is defined using
the image of BDeRhamPlus. The remaining missing results are the
actual Galois action, existence of the Fontaine uniformizer,
exhaustiveness/separatedness and the Tate–Sen invariant calculation
on the graded pieces (including degree zero). -/
namespace PaperIIClean.Manuscript.FinitePeriod
noncomputable section
variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬ IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
local instance : CommRing (BDeRham R p) := by
  unfold BDeRham
  infer_instance
local instance : Algebra (BDeRhamPlus R p) (BDeRham R p) := by
  unfold BDeRham
  infer_instance
variable {L H : Type*} [Field L] [Group H]

def fontaineTFil (t : (BDeRham R p)ˣ) (n : ℤ) : Set (BDeRham R p) :=
  {b | ∃ a : BDeRhamPlus R p,
    (((t ^ n : (BDeRham R p)ˣ) : BDeRham R p) *
      algebraMap (BDeRhamPlus R p) (BDeRham R p) a) = b}

theorem fontaine_fixed_from_graded_pieces
    (t : (BDeRham R p)ˣ)
    (act : H →* (BDeRham R p ≃+* BDeRham R p))
    (j : L →+* BDeRham R p)
    (hj : ∀ h l, act h (j l) = j l)
    (hexh : ∀ b : BDeRham R p, ∃ n : ℕ, b ∈ fontaineTFil R p t (-(n : ℤ)))
    (hsep : ∀ b : BDeRham R p, (∀ n : ℕ, b ∈ fontaineTFil R p t ((n : ℤ)+1)) → b = 0)
    (hstep : ∀ (n : ℤ) (b : BDeRham R p), n ≠ 0 →
      (∀ h : H, act h b = b) → b ∈ fontaineTFil R p t n →
      b ∈ fontaineTFil R p t (n+1))
    (hzero : ∀ b : BDeRham R p, (∀ h : H, act h b = b) →
      b ∈ fontaineTFil R p t 0 →
      ∃ l : L, b - j l ∈ fontaineTFil R p t 1)
    (b : BDeRham R p) :
    (∀ h : H, act h b = b) ↔ b ∈ Set.range j := by
  constructor
  · intro hb
    have hneg : ∀ n : ℕ, b ∈ fontaineTFil R p t (-(n : ℤ)) →
        b ∈ fontaineTFil R p t 0 := by
      intro n
      induction n with
      | zero => simpa
      | succ n ih =>
        intro hn
        have hh := hstep (-((n+1 : ℕ) : ℤ)) b (by omega) hb hn
        apply ih
        have he : -((n+1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
        rwa [he] at hh
    obtain ⟨n,hn⟩ := hexh b
    obtain ⟨l,hl⟩ := hzero b hb (hneg n hn)
    have hd : ∀ h : H, act h (b-j l) = b-j l := by
      intro h
      rw [map_sub,hb h,hj h l]
    have hp : ∀ n : ℕ, b-j l ∈ fontaineTFil R p t ((n : ℤ)+1) := by
      intro n
      induction n with
      | zero => simpa using hl
      | succ n ih =>
        have hh := hstep ((n : ℤ)+1) (b-j l) (by omega) hd ih
        have he : (n : ℤ)+1+1 = ((n+1 : ℕ) : ℤ)+1 := by omega
        rwa [he] at hh
    exact ⟨l,(sub_eq_zero.mp (hsep (b-j l) hp)).symm⟩
  · rintro ⟨l,rfl⟩ h
    exact hj h l

theorem fontaine_field_filtration_intersection
    (t : (BDeRham R p)ˣ) (j : L →+* BDeRham R p)
    (hmono : ∀ i j : ℤ, i ≤ j → fontaineTFil R p t j ⊆ fontaineTFil R p t i)
    (hzero : ∀ l : L, j l ∈ fontaineTFil R p t 0)
    (hone : ∀ l : L, j l ∈ fontaineTFil R p t 1 → l = 0) :
    (∀ n ≤ 0, ∀ l : L, j l ∈ fontaineTFil R p t n) ∧
    (∀ n > 0, ∀ l : L, j l ∈ fontaineTFil R p t n ↔ l = 0) := by
  refine ⟨fun n hn l => hmono n 0 hn (hzero l), ?_⟩
  intro n hn l
  constructor
  · intro hl
    exact hone l (hmono 1 n (by omega) hl)
  · intro hl
    subst l
    refine ⟨0,?_⟩
    simp

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.fontaineTFil
#print axioms PaperIIClean.Manuscript.FinitePeriod.fontaine_fixed_from_graded_pieces
#print axioms PaperIIClean.Manuscript.FinitePeriod.fontaine_field_filtration_intersection
