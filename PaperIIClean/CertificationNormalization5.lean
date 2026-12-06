import PaperIIClean.IntegratedTrace5

/-! #5: choose the residue character on the actual named prime, not
an arbitrary character of the same order. Prove the normalization
identity for that choice. The GPRV effective motive trace theorem
on the actual good specialization is a separate comparison. -/
namespace PaperIIClean.Manuscript.ResidueCharacter
open NumberField Ideal
open PaperIIClean.Manuscript.Normalization
noncomputable section
variable (N q : ℕ) [NeZero N] [Fact (Nat.Prime q)]
variable (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {N} ℚ F]
variable (P : Ideal (𝓞 F)) [P.IsMaximal]
variable [P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))]
variable (E : Type*) [Field E] (emb : F →+* E)

theorem named_prime_normalization
    (hq : ¬ q ∣ N) (m : ℕ) :
    letI := Ideal.Quotient.field P
    letI := Fintype.ofFinite (𝓞 F ⧸ P)
    letI := Classical.decEq (𝓞 F ⧸ P)
    ∀ [NeZero (Fintype.card (𝓞 F ⧸ P) - 1)]
      [HasEnoughRootsOfUnity E (Monoid.exponent (𝓞 F ⧸ P)ˣ)]
      [Fintype (MulChar (𝓞 F ⧸ P) E)],
      ∃ (r : rootsOfUnity N E ≃* rootsOfUnity N (𝓞 F ⧸ P))
        (hd : N ∣ Fintype.card (𝓞 F ⧸ P)ˣ)
        (chi : MulChar (𝓞 F ⧸ P) E)
        (e : Multiplicative (ZMod (Fintype.card (𝓞 F ⧸ P)-1)) ≃*
          MulChar (𝓞 F ⧸ P) E),
        orderOf chi = N ∧
        (∀ x : rootsOfUnity N (𝓞 F),
          r (restrictRootsOfUnity (emb.comp (algebraMap (𝓞 F) F)) N x) =
            restrictRootsOfUnity (Ideal.Quotient.mk P) N x) ∧
        (∀ x : (𝓞 F ⧸ P)ˣ, chi (x : 𝓞 F ⧸ P) =
          (((r.symm (residuePower (𝓞 F ⧸ P) N hd x) : rootsOfUnity N E) : Eˣ) : E)) ∧
        (∀ (psi : AddChar (𝓞 F ⧸ P) E), psi ≠ 1 → ∀ t : 𝓞 F ⧸ P,
          gprvSymmetricSum (Fintype.card (𝓞 F ⧸ P)-1) e (-1)
            ((m*((Fintype.card (𝓞 F ⧸ P)-1)/N) : ℕ) :
              ZMod (Fintype.card (𝓞 F ⧸ P)-1)) psi t =
            mccarthySymmetricSum (Fintype.card (𝓞 F ⧸ P)-1) (chi^m) psi t) := by
  classical
  letI := Ideal.Quotient.field P
  letI := Fintype.ofFinite (𝓞 F ⧸ P)
  letI := Classical.decEq (𝓞 F ⧸ P)
  intro hne hroots hchars
  obtain ⟨r,hd,chi,hord,hr,hchi⟩ :=
    prescribed_residue_character N q F P E emb hq
  obtain ⟨e,_,he⟩ := finite_field_prescribed_character_alignment chi N hord
  refine ⟨r,hd,chi,e,hord,hr,hchi,?_⟩
  intro psi hpsi t
  have hu : e (Multiplicative.ofAdd
      (((-1 : (ZMod (Fintype.card (𝓞 F ⧸ P)-1))ˣ) :
          ZMod (Fintype.card (𝓞 F ⧸ P)-1)) *
        (((Fintype.card (𝓞 F ⧸ P)-1)/N : ℕ) :
          ZMod (Fintype.card (𝓞 F ⧸ P)-1)))) =
      (e (Multiplicative.ofAdd (((Fintype.card (𝓞 F ⧸ P)-1)/N : ℕ) :
          ZMod (Fintype.card (𝓞 F ⧸ P)-1))))⁻¹ := by
    change e (Multiplicative.ofAdd ((-1 : ZMod (Fintype.card (𝓞 F ⧸ P)-1))*_)) = _
    rw [neg_one_mul]
    exact map_inv e _
  exact specialized_gprv_eq_mccarthy _ N m e (-1) chi he hu psi hpsi t

end
end PaperIIClean.Manuscript.ResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.named_prime_normalization
