import PaperIIClean.EmbeddedResidue5

/-! The character of the actual residue field is constructed from
the specified prime and coefficient embedding. The GPRV effective
motive trace theorem is not asserted here. -/
namespace PaperIIClean.Manuscript.ResidueCharacter
open NumberField Ideal
noncomputable section
variable (n q : ℕ) [NeZero n] [Fact (Nat.Prime q)]
variable (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]
variable (P : Ideal (𝓞 F)) [P.IsMaximal]
variable [P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))]
variable (E : Type*) [Field E] (emb : F →+* E)

theorem prescribed_residue_character (hq : ¬ q ∣ n) :
    letI := Ideal.Quotient.field P
    letI := Fintype.ofFinite (𝓞 F ⧸ P)
    letI := Fintype.ofFinite (𝓞 F ⧸ P)ˣ
    ∃ (e : rootsOfUnity n E ≃* rootsOfUnity n (𝓞 F ⧸ P))
      (hd : n ∣ Fintype.card (𝓞 F ⧸ P)ˣ)
      (chi : MulChar (𝓞 F ⧸ P) E),
      orderOf chi = n ∧
      (∀ x : rootsOfUnity n (𝓞 F),
        e (restrictRootsOfUnity (emb.comp (algebraMap (𝓞 F) F)) n x) =
          restrictRootsOfUnity (Ideal.Quotient.mk P) n x) ∧
      (∀ x : (𝓞 F ⧸ P)ˣ,
        chi (x : 𝓞 F ⧸ P) =
          (((e.symm (residuePower (𝓞 F ⧸ P) n hd x) : rootsOfUnity n E) : Eˣ) : E)) := by
  classical
  letI := Ideal.Quotient.field P
  letI := Fintype.ofFinite (𝓞 F ⧸ P)
  letI := Fintype.ofFinite (𝓞 F ⧸ P)ˣ
  have hd := (PaperIIClean.Manuscript.CyclotomicLocalFacts.away_prime_ramification_and_reduction
    n q F P hq).2.2
  rw [Nat.card_eq_fintype_card, ← Fintype.card_units] at hd
  obtain ⟨e,he⟩ := coefficient_residue_equiv n q F P E emb hq
  refine ⟨e,hd,liftedResidueCharacter (𝓞 F ⧸ P) E n hd e,
    lifted_character_exact_order (𝓞 F ⧸ P) E n hd e,he,?_⟩
  intro x
  exact lifted_character_on_units (𝓞 F ⧸ P) E n hd e x

end
end PaperIIClean.Manuscript.ResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.prescribed_residue_character
