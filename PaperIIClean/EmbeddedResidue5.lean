import PaperIIClean.PrimeReduction5

/-! Transport the actual prime reduction through the chosen coefficient
field embedding. No GPRV geometric motive comparison is asserted. -/
namespace PaperIIClean.Manuscript.ResidueCharacter
open NumberField Ideal
noncomputable section
variable (n q : ℕ) [NeZero n] [Fact (Nat.Prime q)]
variable (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]
variable (P : Ideal (𝓞 F)) [P.IsMaximal]
variable [P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))]
variable (E : Type*) [Field E] (emb : F →+* E)

/-- Both reduction and embedding carry the same integral primitive
root. Hence the coefficient roots and residue roots are identified
by an actual multiplicative equivalence. -/
theorem coefficient_residue_equiv (hq : ¬ q ∣ n) :
    ∃ e : rootsOfUnity n E ≃* rootsOfUnity n (𝓞 F ⧸ P),
      ∀ x : rootsOfUnity n (𝓞 F),
        e (restrictRootsOfUnity (emb.comp (algebraMap (𝓞 F) F)) n x) =
          restrictRootsOfUnity (Ideal.Quotient.mk P) n x := by
  classical
  letI := Ideal.Quotient.field P
  let f : 𝓞 F →+* E := emb.comp (algebraMap (𝓞 F) F)
  have hi : Function.Injective f :=
    emb.injective.comp (RingOfIntegers.coe_injective)
  let hz := IsCyclotomicExtension.zeta_spec n ℚ F
  have hzint := hz.toInteger_isPrimitiveRoot
  let ee := reductionRootsEquiv n f hz.toInteger hzint (hzint.map_of_injective hi)
  obtain ⟨er,her⟩ := named_prime_reduction_equiv n q F P hq
  refine ⟨ee.symm.trans er,?_⟩
  intro x
  change er (ee.symm (ee x)) = _
  rw [MulEquiv.symm_apply_apply,her]

end
end PaperIIClean.Manuscript.ResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.coefficient_residue_equiv
