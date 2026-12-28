import PaperIIClean.ActualEulerScheme

/-! The deck maps on the actual generic algebra multiply as expected.
In particular the N-th iterate is the identity on the entire algebra. -/
namespace PaperIIClean.Manuscript.EulerScheme
noncomputable section
variable (F : Type*) [Field F] (N : ℕ) (xi : F)

theorem generic_deck_product (z w : RatFunc F) (hz : z^N = 1) (hw : w^N = 1) :
    (genericDeck F N xi z hz).comp (genericDeck F N xi w hw) =
    genericDeck F N xi (z*w) (by rw [mul_pow, hz, hw, one_mul]) := by
  apply AdjoinRoot.ringHom_ext
  · ext b
    simp only [RingHom.comp_apply, generic_deck_base]
  · simp only [RingHom.comp_apply, generic_deck_root, map_mul, generic_deck_base]
    rw [← mul_assoc, mul_comm (AdjoinRoot.of (genericEulerPolynomial F N xi) w)
      (AdjoinRoot.of (genericEulerPolynomial F N xi) z)]

theorem generic_deck_one :
    genericDeck F N xi 1 (one_pow N) = RingHom.id (genericEulerAlgebra F N xi) := by
  apply AdjoinRoot.ringHom_ext
  · ext b
    simp only [RingHom.comp_apply, generic_deck_base, RingHom.id_apply]
  · rw [generic_deck_root, map_one, one_mul, RingHom.id_apply]

theorem generic_deck_period (z : RatFunc F) (hz : z^N = 1)
    (v : genericEulerAlgebra F N xi) : (genericDeck F N xi z hz)^[N] v = v := by
  have aux (j : ℕ) : ∃ (w : RatFunc F) (hw : w^N = 1),
      w = z^j ∧ (genericDeck F N xi z hz)^[j] v = genericDeck F N xi w hw v := by
    induction j with
    | zero =>
      refine ⟨1,one_pow N,(pow_zero z).symm,?_⟩
      simp only [Function.iterate_zero_apply, generic_deck_one, RingHom.id_apply]
    | succ j ih =>
      obtain ⟨w,hw,he,hv⟩ := ih
      refine ⟨z*w,by rw [mul_pow, hz, hw, one_mul],by rw [he, pow_succ'],?_⟩
      rw [Function.iterate_succ_apply', hv]
      exact congrArg (fun f : genericEulerAlgebra F N xi →+* genericEulerAlgebra F N xi => f v)
        (generic_deck_product F N xi z w hz hw)
  obtain ⟨w,hw,he,hv⟩ := aux N
  have hw1 : w = 1 := he.trans hz
  clear he
  subst w
  rw [hv, generic_deck_one, RingHom.id_apply]

end
end PaperIIClean.Manuscript.EulerScheme
