import PaperIIClean.GeometricNormalization58

/-! #5/#8 on the actual named residue field and the absolute Galois
group of the cyclotomic field. The arithmetic lift and residue map
must still be identified with the actual decomposition group, and
the GPRV effective realization comparison remains a cited input. -/
namespace PaperIIClean.Manuscript.ResidueCharacter
open NumberField Ideal
open PaperIIClean.Manuscript.Normalization
open PaperIIClean.Manuscript.FrobeniusConvention
noncomputable section
set_option maxHeartbeats 6000000
variable (N q : ℕ) [NeZero N] [Fact (Nat.Prime q)]
variable (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {N} ℚ F]
variable (P : Ideal (𝓞 F)) [P.IsMaximal]
variable [P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))]
variable (E : Type*) [Field E] (emb : F →+* E)
variable {D V W : Type*} [Group D]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]

theorem named_prime_geometric_normalization
    (hq : ¬ q ∣ N) (m : ℕ) (rho : Representation E (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) V) :
    letI := Ideal.Quotient.field P
    letI := Fintype.ofFinite (𝓞 F ⧸ P)
    letI := Classical.decEq (𝓞 F ⧸ P)
    ∀ [NeZero (Fintype.card (𝓞 F ⧸ P)-1)]
      [HasEnoughRootsOfUnity E (Monoid.exponent (𝓞 F ⧸ P)ˣ)]
      [Fintype (MulChar (𝓞 F ⧸ P) E)]
      (psi : AddChar (𝓞 F ⧸ P) E), psi ≠ 1 →
      ∀ (num den : 𝓞 F),
      (Ideal.Quotient.mk P num ≠ 0) →
      (Ideal.Quotient.mk P den ≠ 0) →
      (Ideal.Quotient.mk P (num-den) ≠ 0) →
      ∀ (lift : D →* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
        (res : D →* (AlgebraicClosure (𝓞 F ⧸ P) ≃ₐ[𝓞 F ⧸ P] AlgebraicClosure (𝓞 F ⧸ P)))
        (a : D),
      res a = arithmeticFrobenius (𝓞 F ⧸ P) (AlgebraicClosure (𝓞 F ⧸ P)) →
      ∀ (pb : (AlgebraicClosure (𝓞 F ⧸ P) ≃ₐ[𝓞 F ⧸ P] AlgebraicClosure (𝓞 F ⧸ P)) →
          (W ≃ₗ[E] W))
        (hone : pb 1 = 1) (hmul : ∀ g h, pb (g*h) = pb h * pb g)
        (cmp : V ≃ₗ[E] W) (jacobi : D →* Eˣ),
      (∀ g x, cmp (rho (lift g) x) = (jacobi g : E) •
        actionOfPullback (𝓞 F ⧸ P) (AlgebraicClosure (𝓞 F ⧸ P)) pb hone hmul (res g) (cmp x)) →
      let t := Ideal.Quotient.mk P num / Ideal.Quotient.mk P den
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
          LinearMap.trace E W ((jacobi a⁻¹ : E) •
            (pb (arithmeticFrobenius (𝓞 F ⧸ P)
              (AlgebraicClosure (𝓞 F ⧸ P)))).toLinearMap) =
            gprvSymmetricSum (Fintype.card (𝓞 F ⧸ P)-1) e u
              ((m*((Fintype.card (𝓞 F ⧸ P)-1)/N) : ℕ) : ZMod (Fintype.card (𝓞 F ⧸ P)-1)) psi t) →
      t ≠ 0 ∧ t ≠ 1 ∧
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
          LinearMap.trace E V (rho (lift a⁻¹)) := by
  classical
  letI := Ideal.Quotient.field P
  letI := Fintype.ofFinite (𝓞 F ⧸ P)
  letI := Classical.decEq (𝓞 F ⧸ P)
  intro hne hroots hchars psi hpsi num den hnum hden hdiff lift res a ha
    pb hone hmul cmp jacobi he
  dsimp only
  intro hG2
  have hgood := good_fraction_reduction (Ideal.Quotient.mk P) num den hnum hden hdiff
  refine ⟨hgood.1,hgood.2,?_⟩
  apply normalization_and_trace_assembly N q F P E emb hq m rho (lift a⁻¹)
    psi hpsi (Ideal.Quotient.mk P num / Ideal.Quotient.mk P den)
  intro r hd chi hord hr hchi e u h1 h2
  rw [geometric_trace_transport_twisted lift res a ha pb hone hmul rho cmp jacobi he]
  exact hG2 r hd chi hord hr hchi e u h1 h2

end
end PaperIIClean.Manuscript.ResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.named_prime_geometric_normalization
