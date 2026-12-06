import PaperIIClean.ActualCharacterNormalization

/-! Proposition 2.4 (#5), actual prescribed character alignment and sum
comparison. GPRV equation (34), its geometric trace theorem (G2), and the
identification of its residue character are still correspondence obligations. -/
namespace PaperIIClean.Manuscript.Normalization
open scoped BigOperators
noncomputable section
variable {F E : Type*} [Field F] [Fintype F] [Field E]

theorem prescribed_actual_normalization
    [HasEnoughRootsOfUnity E (Monoid.exponent Fˣ)]
    [NeZero (Fintype.card F - 1)] [Fintype (MulChar F E)]
    (chi : MulChar F E) (N m : ℕ) (hchi : orderOf chi = N)
    (psi : AddChar F E) (hpsi : psi ≠ 1) (x : F) :
    ∃ e : Multiplicative (ZMod (Fintype.card F - 1)) ≃* MulChar F E,
      N ∣ Fintype.card F - 1 ∧
      e (Multiplicative.ofAdd (((Fintype.card F - 1)/N : ℕ) :
        ZMod (Fintype.card F - 1))) = chi ∧
      (_root_.gaussSum (1 : MulChar F E) psi)^2 = 1 ∧
      gaussSum (Fintype.card F - 1)
        (fun j => _root_.gaussSum (e (Multiplicative.ofAdd j)) psi)
        (fun j => (e (Multiplicative.ofAdd j)) x)
        ((m*((Fintype.card F - 1)/N) : ℕ) : ZMod (Fintype.card F - 1))
        (-((m*((Fintype.card F - 1)/N) : ℕ) : ZMod (Fintype.card F - 1))) =
      -(1/((Fintype.card F - 1 : ℕ) : E)) * ∑ A : MulChar F E,
        (_root_.gaussSum (A * chi^m) psi *
         _root_.gaussSum (A * (chi^m)⁻¹) psi *
         (_root_.gaussSum A⁻¹ psi)^2) /
        (_root_.gaussSum (chi^m) psi * _root_.gaussSum ((chi^m)⁻¹) psi) * A x := by
  obtain ⟨e, hd, he⟩ := finite_field_prescribed_character_alignment chi N hchi
  exact ⟨e, hd, he, actual_trivial_lower_gauss_square psi hpsi,
    aligned_actual_gauss_sum (Fintype.card F - 1) N m e chi he psi x⟩

end
end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.prescribed_actual_normalization
