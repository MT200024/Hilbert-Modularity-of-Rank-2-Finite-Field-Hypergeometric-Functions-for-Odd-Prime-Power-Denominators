import PaperIIClean.Focus5Normalization

/-! Manuscript lines 607--675: actual multiplicative characters.
GPRV Definition 6.3 fixes the inverse residue-character convention.
This lemma derives the resulting equality of normalized sums rather
than taking the congruence of exponents as an extra assumption. -/
namespace PaperIIClean.Manuscript.Normalization
open scoped BigOperators
noncomputable section
variable {F E : Type*} [Field F] [Fintype F] [Field E]

theorem inverse_character_generator_comparison (Q : ℕ) [NeZero Q]
    [Fintype (MulChar F E)]
    (e : Multiplicative (ZMod Q) ≃* MulChar F E)
    (u : (ZMod Q)ˣ) (h : ZMod Q)
    (hu : e (Multiplicative.ofAdd ((u : ZMod Q)*h)) =
      (e (Multiplicative.ofAdd h))⁻¹)
    (psi : AddChar F E) (x : F) :
    gaussSum Q (fun j => _root_.gaussSum
        (e (Multiplicative.ofAdd ((u : ZMod Q)*j))) psi)
      (fun j => (e (Multiplicative.ofAdd ((u : ZMod Q)*j))) x) h (-h) =
    -(1/(Q : E)) * ∑ A : MulChar F E,
        (_root_.gaussSum (A * e (Multiplicative.ofAdd h)) psi *
         _root_.gaussSum (A * e (Multiplicative.ofAdd (-h))) psi *
         (_root_.gaussSum A⁻¹ psi)^2) /
        (_root_.gaussSum (e (Multiplicative.ofAdd h)) psi *
         _root_.gaussSum (e (Multiplicative.ofAdd (-h))) psi) * A x := by
  have hneg : (u : ZMod Q)*h = -h := by
    have hh : Multiplicative.ofAdd ((u : ZMod Q)*h) =
        Multiplicative.ofAdd (-h) := by
      apply e.injective
      rw [hu]
      exact (map_inv e (Multiplicative.ofAdd h)).symm
    exact congrArg Multiplicative.toAdd hh
  have hz : ((u : ZMod Q)+1)*h = 0 := by
    rw [add_mul, one_mul, hneg, neg_add_cancel]
  rw [change_generator_opposite Q u
    (fun j => _root_.gaussSum (e (Multiplicative.ofAdd j)) psi)
    (fun j => (e (Multiplicative.ofAdd j)) x) h hz,
    actual_character_sum_reindex]

/-- The inverse alignment at the order-N generator implies inverse
alignment for the top exponent m, by genuine character powers. -/
theorem inverse_residue_alignment_top (Q : ℕ) [NeZero Q]
    (e : Multiplicative (ZMod Q) ≃* MulChar F E)
    (u : (ZMod Q)ˣ) (d : ZMod Q) (m : ℕ)
    (hu : e (Multiplicative.ofAdd ((u : ZMod Q)*d)) =
      (e (Multiplicative.ofAdd d))⁻¹) :
    e (Multiplicative.ofAdd ((u : ZMod Q)*((m : ZMod Q)*d))) =
      (e (Multiplicative.ofAdd ((m : ZMod Q)*d)))⁻¹ := by
  have hd : (u : ZMod Q)*d = -d := by
    have hh : Multiplicative.ofAdd ((u : ZMod Q)*d) =
        Multiplicative.ofAdd (-d) := by
      apply e.injective
      rw [hu]
      exact (map_inv e (Multiplicative.ofAdd d)).symm
    exact congrArg Multiplicative.toAdd hh
  have hm : (u : ZMod Q)*((m : ZMod Q)*d) = -((m : ZMod Q)*d) := by
    calc
      _ = (m : ZMod Q)*((u : ZMod Q)*d) := by ring
      _ = _ := by rw [hd, mul_neg]
  rw [hm]
  exact map_inv e (Multiplicative.ofAdd ((m : ZMod Q)*d))

end
end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.inverse_character_generator_comparison
#print axioms PaperIIClean.Manuscript.Normalization.inverse_residue_alignment_top
