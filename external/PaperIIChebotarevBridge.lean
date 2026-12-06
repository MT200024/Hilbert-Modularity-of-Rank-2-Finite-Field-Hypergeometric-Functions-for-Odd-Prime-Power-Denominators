import CebotarevDensity.Main

/-! Actual Chebotarev on a finite Galois quotient, outside a finite set
of excluded primes. The absolute Galois quotient identification and
geometric trace comparison remain separate. Native upstream toolchain. -/
open NumberField
namespace PaperIIExternal
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [FiniteDimensional K L]

theorem good_prime_in_every_class
    (bad : Set (Ideal (𝓞 K))) (hbad : bad.Finite)
    (C : ConjClasses Gal(L/K)) :
    ∃ q : Ideal (𝓞 K), q.IsPrime ∧ Chebotarev.UnramifiedIn K L q ∧
      Chebotarev.frobeniusClass K L q = C ∧ q ∉ bad := by
  have h := (Chebotarev.infinite_setOf_frobenius_class (K := K) (L := L) C).diff hbad
  obtain ⟨q,hq⟩ := h.nonempty
  exact ⟨q,hq.1.1,hq.1.2.1,hq.1.2.2,hq.2⟩

theorem class_functions_equal_from_good_primes {A : Type*}
    (bad : Set (Ideal (𝓞 K))) (hbad : bad.Finite)
    (f g : ConjClasses Gal(L/K) → A)
    (h : ∀ q : Ideal (𝓞 K), q.IsPrime → Chebotarev.UnramifiedIn K L q →
      q ∉ bad → f (Chebotarev.frobeniusClass K L q) =
        g (Chebotarev.frobeniusClass K L q)) : f = g := by
  funext C
  obtain ⟨q,hq,hu,hC,hnot⟩ := good_prime_in_every_class (L := L) bad hbad C
  simpa only [hC] using h q hq hu hnot

end PaperIIExternal
#print axioms Chebotarev.chebotarev_density
#print axioms PaperIIExternal.good_prime_in_every_class
#print axioms PaperIIExternal.class_functions_equal_from_good_primes
