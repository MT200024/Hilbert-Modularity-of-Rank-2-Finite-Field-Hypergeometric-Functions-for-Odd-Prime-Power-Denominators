import PaperIIClean.FontaineFilteredFixedRing

/-! Derive the fixed-ring induction's two graded-step hypotheses from
equivariant residue maps on the actual filtration. This does NOT
prove the Tate--Sen invariant calculations on C_p(n). -/
namespace PaperIIClean.Manuscript.FinitePeriod
noncomputable section
variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬ IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
local instance : CommRing (BDeRham R p) := by
  unfold BDeRham
  infer_instance
variable {L H : Type*} [Field L] [Group H]

theorem fontaine_fixed_via_equivariant_residues
    (t : (BDeRham R p)ˣ)
    (act : H →* (BDeRham R p ≃+* BDeRham R p))
    (j : L →+* BDeRham R p)
    (hj : ∀ h l, act h (j l) = j l)
    (hexh : ∀ b : BDeRham R p, ∃ n : ℕ, b ∈ fontaineTFil R p t (-(n : ℤ)))
    (hsep : ∀ b : BDeRham R p, (∀ n : ℕ, b ∈ fontaineTFil R p t ((n : ℤ)+1)) → b = 0)
    (D : ℤ → Type*) [∀ n, Zero (D n)]
    (r : ∀ n, BDeRham R p → D n)
    (a : ∀ n, H → D n → D n)
    (hequiv : ∀ n h b, b ∈ fontaineTFil R p t n → r n (act h b) = a n h (r n b))
    (hker : ∀ n b, b ∈ fontaineTFil R p t n → r n b = 0 →
      b ∈ fontaineTFil R p t (n+1))
    (hvanish : ∀ n, n ≠ 0 → ∀ x : D n, (∀ h, a n h x = x) → x = 0)
    (hzero : ∀ x : D 0, (∀ h, a 0 h x = x) → ∃ l : L, r 0 (j l) = x)
    (hsub : ∀ b l, b ∈ fontaineTFil R p t 0 → r 0 (j l) = r 0 b →
      b-j l ∈ fontaineTFil R p t 1)
    (b : BDeRham R p) : (∀ h : H, act h b = b) ↔ b ∈ Set.range j := by
  apply fontaine_fixed_from_graded_pieces R p t act j hj hexh hsep
  · intro n x hn hx hfil
    apply hker n x hfil
    apply hvanish n hn
    intro h
    rw [← hequiv n h x hfil, hx h]
  · intro x hx hfil
    have hr : ∀ h, a 0 h (r 0 x) = r 0 x := by
      intro h
      rw [← hequiv 0 h x hfil, hx h]
    obtain ⟨l,hl⟩ := hzero (r 0 x) hr
    exact ⟨l,hsub x l hfil hl⟩

end
end PaperIIClean.Manuscript.FinitePeriod
#print axioms PaperIIClean.Manuscript.FinitePeriod.fontaine_fixed_via_equivariant_residues
