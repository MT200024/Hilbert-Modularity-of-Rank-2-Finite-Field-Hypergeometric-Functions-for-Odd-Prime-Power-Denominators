import PaperIIClean.AssemblyNormalization5

/-! #5: literal good specialization of a rational point on the named
residue field. The alignment is universal in the chosen GPRV generator,
not only existential. The geometric motive comparison remains separate. -/
namespace PaperIIClean.Manuscript.ResidueCharacter
open NumberField Ideal
open PaperIIClean.Manuscript.Normalization
noncomputable section

/-- At the prime, the numerator, denominator and their difference
are units precisely when the fraction avoids zero and one. This
elementary implication is used to check the good-specialization input. -/
theorem good_fraction_reduction {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) (a b : R)
    (ha : red a ≠ 0) (hb : red b ≠ 0) (hab : red (a-b) ≠ 0) :
    red a / red b ≠ 0 ∧ red a / red b ≠ 1 := by
  refine ⟨div_ne_zero ha hb,?_⟩
  intro h
  have e : red a = red b := ((div_eq_iff hb).mp h).trans (one_mul _)
  apply hab
  rw [map_sub,e,sub_self]

/-- The finite sum identity holds for every aligned pair of generators.
The character itself is specified, so the normalization does not
depend on an existential choice of generator. -/
theorem all_aligned_generator_normalizations
    {F E : Type*} [Field F] [Fintype F] [Field E]
    [HasEnoughRootsOfUnity E (Monoid.exponent Fˣ)]
    [NeZero (Fintype.card F - 1)] [Fintype (MulChar F E)]
    (N m : ℕ) (chi : MulChar F E) (hc : orderOf chi = N)
    (psi : AddChar F E) (hpsi : psi ≠ 1) (t : F) :
    (∃ e : Multiplicative (ZMod (Fintype.card F-1)) ≃* MulChar F E,
      e (Multiplicative.ofAdd (((Fintype.card F-1)/N : ℕ) :
        ZMod (Fintype.card F-1))) = chi) ∧
    (∀ (e : Multiplicative (ZMod (Fintype.card F-1)) ≃* MulChar F E)
      (u : (ZMod (Fintype.card F-1))ˣ),
      e (Multiplicative.ofAdd (((Fintype.card F-1)/N : ℕ) :
        ZMod (Fintype.card F-1))) = chi →
      e (Multiplicative.ofAdd ((u : ZMod (Fintype.card F-1)) *
        (((Fintype.card F-1)/N : ℕ) : ZMod (Fintype.card F-1)))) = chi⁻¹ →
      mccarthySymmetricSum (Fintype.card F-1) (chi^m) psi t =
        gprvSymmetricSum (Fintype.card F-1) e u
          ((m*((Fintype.card F-1)/N) : ℕ) : ZMod (Fintype.card F-1)) psi t) := by
  obtain ⟨e,_,he⟩ := finite_field_prescribed_character_alignment chi N hc
  refine ⟨⟨e,he⟩,?_⟩
  intro e u h h'
  have hu : e (Multiplicative.ofAdd ((u : ZMod (Fintype.card F-1)) *
        (((Fintype.card F-1)/N : ℕ) : ZMod (Fintype.card F-1)))) =
      (e (Multiplicative.ofAdd (((Fintype.card F-1)/N : ℕ) :
        ZMod (Fintype.card F-1))))⁻¹ := h'.trans (congrArg Inv.inv h).symm
  exact (specialized_gprv_eq_mccarthy _ N m e u chi h hu psi hpsi t).symm

end
end PaperIIClean.Manuscript.ResidueCharacter
#print axioms PaperIIClean.Manuscript.ResidueCharacter.good_fraction_reduction
#print axioms PaperIIClean.Manuscript.ResidueCharacter.all_aligned_generator_normalizations
