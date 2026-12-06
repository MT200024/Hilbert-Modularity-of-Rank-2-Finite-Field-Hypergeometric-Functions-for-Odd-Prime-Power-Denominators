import PaperIIClean.NextBoundary5
import PaperIIClean.CyclotomicPrimeRamification

/-! Reduction on actual roots of unity is bijective when a primitive
root remains primitive. Instantiate this at the named prime quotient
using the certified cyclotomic local facts. -/
namespace PaperIIClean.Manuscript.ResidueCharacter
noncomputable section
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

theorem reduction_roots_bijective (N : ℕ) [NeZero N]
    (f : R →+* S) (z : R) (hz : IsPrimitiveRoot z N)
    (hf : IsPrimitiveRoot (f z) N) :
    Function.Bijective (restrictRootsOfUnity f N) := by
  constructor
  · intro x y hxy
    obtain ⟨i,hi,hx⟩ := hz.eq_pow_of_pow_eq_one
      ((mem_rootsOfUnity' N (x : Rˣ)).mp x.property)
    obtain ⟨j,hj,hy⟩ := hz.eq_pow_of_pow_eq_one
      ((mem_rootsOfUnity' N (y : Rˣ)).mp y.property)
    have he := congrArg (fun t : rootsOfUnity N S => ((t : Sˣ) : S)) hxy
    change f ((x : Rˣ) : R) = f ((y : Rˣ) : R) at he
    rw [← hx, ← hy, map_pow, map_pow] at he
    have hij := hf.pow_inj hi hj he
    apply Subtype.ext
    apply Units.ext
    rw [← hx, ← hy, hij]
  · intro y
    obtain ⟨i,hi,hy⟩ := hf.eq_pow_of_pow_eq_one
      ((mem_rootsOfUnity' N (y : Sˣ)).mp y.property)
    refine ⟨hz.toRootsOfUnity ^ i, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change f (((hz.toRootsOfUnity ^ i : rootsOfUnity N R) : Rˣ) : R) =
      ((y : Sˣ) : S)
    rw [rootsOfUnity.coe_pow]
    change f (z ^ i) = ((y : Sˣ) : S)
    rw [map_pow]
    exact hy

def reductionRootsEquiv (N : ℕ) [NeZero N]
    (f : R →+* S) (z : R) (hz : IsPrimitiveRoot z N)
    (hf : IsPrimitiveRoot (f z) N) :
    rootsOfUnity N R ≃* rootsOfUnity N S :=
  MulEquiv.ofBijective (restrictRootsOfUnity f N)
    (reduction_roots_bijective N f z hz hf)

end

open NumberField Ideal
noncomputable section
variable (n q : ℕ) [NeZero n] [Fact (Nat.Prime q)]
variable (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]
variable (P : Ideal (𝓞 F)) [P.IsMaximal]
variable [P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))]

/-- At the actual prime of the cyclotomic field, reduction on the
integral roots of unity is an equivalence, not a supplied bijection. -/
theorem named_prime_reduction_equiv (hq : ¬ q ∣ n) :
    ∃ e : rootsOfUnity n (𝓞 F) ≃* rootsOfUnity n (𝓞 F ⧸ P),
      ∀ x, e x = restrictRootsOfUnity (Ideal.Quotient.mk P) n x := by
  classical
  letI := Ideal.Quotient.field P
  let hz := IsCyclotomicExtension.zeta_spec n ℚ F
  have hr := (PaperIIClean.Manuscript.CyclotomicLocalFacts.away_prime_ramification_and_reduction
    n q F P hq).2.1
  exact ⟨reductionRootsEquiv n (Ideal.Quotient.mk P) hz.toInteger
    hz.toInteger_isPrimitiveRoot hr, fun _ => rfl⟩

end
end PaperIIClean.Manuscript.ResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.named_prime_reduction_equiv
