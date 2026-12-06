import PaperIIClean.CertificationNormalization5

/-! #5: the trace comparison uses the same prescribed character,
residue prime, coefficient embedding and Frobenius representation.
The geometric assertion of GPRV G2 is deliberately explicit. -/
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

theorem named_prime_effective_trace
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
        (chi : MulChar (𝓞 F ⧸ P) E),
        orderOf chi = N ∧
        (∀ x : rootsOfUnity N (𝓞 F),
          r (restrictRootsOfUnity (emb.comp (algebraMap (𝓞 F) F)) N x) =
            restrictRootsOfUnity (Ideal.Quotient.mk P) N x) ∧
        (∀ x : (𝓞 F ⧸ P)ˣ, chi (x : 𝓞 F ⧸ P) =
          (((r.symm (residuePower (𝓞 F ⧸ P) N hd x) : rootsOfUnity N E) : Eˣ) : E)) ∧
        mccarthySymmetricSum (Fintype.card (𝓞 F ⧸ P)-1) (chi^m) psi t =
          LinearMap.trace E V (rho fr) := by
  classical
  letI := Ideal.Quotient.field P
  letI := Fintype.ofFinite (𝓞 F ⧸ P)
  letI := Classical.decEq (𝓞 F ⧸ P)
  intro hne hroots hchars psi hpsi t hG2
  obtain ⟨r,hd,chi,hord,hr,hchi⟩ := prescribed_residue_character N q F P E emb hq
  exact ⟨r,hd,chi,hord,hr,hchi,
    trace_from_prescribed_order_character chi N m hord psi hpsi t rho fr
      (hG2 r hd chi hord hr hchi)⟩

end
end PaperIIClean.Manuscript.ResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.named_prime_effective_trace
