import PaperIIClean.ActualBoundary5

/-! Exact order of the lifted residue character, using the actual
cyclic unit group. The reduction isomorphism at the named prime and
GPRV's geometric trace comparison remain separate inputs. -/
namespace PaperIIClean.Manuscript.ResidueCharacter
noncomputable section
variable (F E : Type*) [Field F] [Fintype F] [Fintype Fˣ] [Field E]

theorem residuePower_generator_order (N : ℕ)
    (hN : N ∣ Fintype.card Fˣ) :
    ∃ g : Fˣ, orderOf ((residuePower F N hN g : rootsOfUnity N F) : Fˣ) = N := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_eq_fintype_card] at hg
  refine ⟨g, ?_⟩
  rw [residuePower_coe, ← hg]
  exact orderOf_pow_orderOf_div (by rw [hg]; exact Fintype.card_ne_zero)
    (by rw [hg]; exact hN)

theorem lifted_character_exact_order (N : ℕ)
    (hN : N ∣ Fintype.card Fˣ)
    (red : rootsOfUnity N E ≃* rootsOfUnity N F) :
    orderOf (liftedResidueCharacter F E N hN red) = N := by
  let chi := liftedResidueCharacter F E N hN red
  have hupper : chi^N = 1 := by
    apply MulChar.ext
    intro x
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change (liftedResidueCharacter F E N hN red (x : F))^N = 1
    rw [lifted_character_on_units]
    exact (mem_rootsOfUnity' N _).mp (red.symm (residuePower F N hN x)).property
  obtain ⟨g,hg⟩ := residuePower_generator_order F N hN
  have hval : chi g ^ orderOf chi = 1 := by
    rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  change (liftedResidueCharacter F E N hN red (g : F)) ^ orderOf chi = 1 at hval
  rw [lifted_character_on_units] at hval
  have hroot : (red.symm (residuePower F N hN g)) ^ orderOf chi = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact hval
  have hres : residuePower F N hN g ^ orderOf chi = 1 := by
    have h := congrArg red hroot
    simpa only [map_pow,map_one,red.apply_symm_apply] using h
  have hunit : ((residuePower F N hN g : rootsOfUnity N F) : Fˣ) ^ orderOf chi = 1 := by
    exact congrArg (fun z : rootsOfUnity N F => (z : Fˣ)) hres
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one hupper
  · exact (dvd_of_eq hg.symm).trans (orderOf_dvd_of_pow_eq_one hunit)

end
end PaperIIClean.Manuscript.ResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.residuePower_generator_order
#print axioms PaperIIClean.Manuscript.ResidueCharacter.lifted_character_exact_order
