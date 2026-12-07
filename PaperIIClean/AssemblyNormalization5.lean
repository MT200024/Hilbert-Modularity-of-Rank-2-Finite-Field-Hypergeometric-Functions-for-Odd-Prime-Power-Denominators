import PaperIIClean.ActualGPRVTraceComparison

/-! #5: one chosen residue character, with both the sum identity
and trace identity as explicit conclusions. The premise remains
GPRV G2 on the same rho and fr. Actual good-place Frobenius
and specialization correspondence must be reviewed separately. -/
namespace PaperIIClean.Manuscript.ResidueCharacter
open NumberField Ideal
open PaperIIClean.Manuscript.Normalization
noncomputable section
variable (N q : ℕ) [NeZero N] [Fact (Nat.Prime q)]
variable (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {N} ℚ F]
variable (P : Ideal (𝓞 F)) [P.IsMaximal]
variable [P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))]
variable (E : Type*) [Field E] (emb : F →+* E)
variable {G V : Type*} [Group G] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

theorem normalization_and_trace_assembly
    (hq : ¬ q ∣ N) (m : ℕ) (rho : Representation E G V) (fr : G) :
    letI := Ideal.Quotient.field P
    letI := Fintype.ofFinite (𝓞 F ⧸ P)
    letI := Classical.decEq (𝓞 F ⧸ P)
    ∀ [NeZero (Fintype.card (𝓞 F ⧸ P)-1)]
      [HasEnoughRootsOfUnity E (Monoid.exponent (𝓞 F ⧸ P)ˣ)]
      [Fintype (MulChar (𝓞 F ⧸ P) E)]
      (psi : AddChar (𝓞 F ⧸ P) E), psi ≠ 1 → ∀ t : 𝓞 F ⧸ P,
      (∀ (r : rootsOfUnity N E ≃* rootsOfUnity N (𝓞 F ⧸ P))
        (hd : N ∣ Fintype.card (𝓞 F ⧸ P)ˣ)
        (chi : MulChar (𝓞 F ⧸ P) E),
        orderOf chi = N →
        (∀ x : rootsOfUnity N (𝓞 F),
          r (restrictRootsOfUnity (emb.comp (algebraMap (𝓞 F) F)) N x) =
            restrictRootsOfUnity (Ideal.Quotient.mk P) N x) →
        (∀ x : (𝓞 F ⧸ P)ˣ, chi (x : 𝓞 F ⧸ P) =
          (((r.symm (residuePower (𝓞 F ⧸ P) N hd x) : rootsOfUnity N E) : Eˣ) : E)) →
        ∀ (e : Multiplicative (ZMod (Fintype.card (𝓞 F ⧸ P)-1)) ≃* MulChar (𝓞 F ⧸ P) E)
          (u : (ZMod (Fintype.card (𝓞 F ⧸ P)-1))ˣ),
          e (Multiplicative.ofAdd (((Fintype.card (𝓞 F ⧸ P)-1)/N : ℕ) :
            ZMod (Fintype.card (𝓞 F ⧸ P)-1))) = chi →
          e (Multiplicative.ofAdd ((u : ZMod (Fintype.card (𝓞 F ⧸ P)-1)) *
            (((Fintype.card (𝓞 F ⧸ P)-1)/N : ℕ) : ZMod (Fintype.card (𝓞 F ⧸ P)-1)))) = chi⁻¹ →
          LinearMap.trace E V (rho fr) =
            gprvSymmetricSum (Fintype.card (𝓞 F ⧸ P)-1) e u
              ((m*((Fintype.card (𝓞 F ⧸ P)-1)/N) : ℕ) : ZMod (Fintype.card (𝓞 F ⧸ P)-1)) psi t) →
      ∃ (r : rootsOfUnity N E ≃* rootsOfUnity N (𝓞 F ⧸ P))
        (hd : N ∣ Fintype.card (𝓞 F ⧸ P)ˣ)
        (chi : MulChar (𝓞 F ⧸ P) E)
        (e : Multiplicative (ZMod (Fintype.card (𝓞 F ⧸ P)-1)) ≃* MulChar (𝓞 F ⧸ P) E),
        orderOf chi = N ∧
        (∀ x : rootsOfUnity N (𝓞 F),
          r (restrictRootsOfUnity (emb.comp (algebraMap (𝓞 F) F)) N x) =
            restrictRootsOfUnity (Ideal.Quotient.mk P) N x) ∧
        (∀ x : (𝓞 F ⧸ P)ˣ, chi (x : 𝓞 F ⧸ P) =
          (((r.symm (residuePower (𝓞 F ⧸ P) N hd x) : rootsOfUnity N E) : Eˣ) : E)) ∧
        mccarthySymmetricSum (Fintype.card (𝓞 F ⧸ P)-1) (chi^m) psi t =
          gprvSymmetricSum (Fintype.card (𝓞 F ⧸ P)-1) e (-1)
            ((m*((Fintype.card (𝓞 F ⧸ P)-1)/N) : ℕ) : ZMod (Fintype.card (𝓞 F ⧸ P)-1)) psi t ∧
        mccarthySymmetricSum (Fintype.card (𝓞 F ⧸ P)-1) (chi^m) psi t =
          LinearMap.trace E V (rho fr) := by
  classical
  letI := Ideal.Quotient.field P
  letI := Fintype.ofFinite (𝓞 F ⧸ P)
  letI := Classical.decEq (𝓞 F ⧸ P)
  intro hne hroots hchars psi hpsi t hG2
  obtain ⟨r,hd,chi,hord,hr,hchi,ht⟩ :=
    named_prime_effective_trace N q F P E emb hq m rho fr psi hpsi t hG2
  obtain ⟨e,_,he⟩ := finite_field_prescribed_character_alignment chi N hord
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
  exact ⟨r,hd,chi,e,hord,hr,hchi,
    (specialized_gprv_eq_mccarthy _ N m e (-1) chi he hu psi hpsi t).symm,ht⟩
end
end PaperIIClean.Manuscript.ResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.normalization_and_trace_assembly
