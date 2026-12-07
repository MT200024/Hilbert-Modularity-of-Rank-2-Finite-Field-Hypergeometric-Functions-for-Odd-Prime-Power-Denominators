import Lib.PadicHodge.TateSen

/-! Independent strict audit of the actual period-ring constructions.
This is external-native Lean; no compatibility with Paper II is assumed.
Specialize the submodule congruence theorem to the zero submodule. -/
open New
namespace New.Period
variable {p : ℕ} [ThePrime p] (Γ : Type*) [Group Γ] [OverGp Γ p]

theorem paperII_bdR_fixed_element {x : BdR}
    (hx : ∀ g : Γ, toGp g • x = x) :
    ∃ a : localFieldOf Γ, x = algebraMap (PadicAlgCl p) BdR a.val := by
  obtain ⟨a,ha⟩ := BdR.exists_sub_mem_of_smul_sub_mem Γ
    (⊥ : Submodule BdRPlus BdR) (x := x) (fun g => by
      rw [hx g,sub_self]
      exact Submodule.zero_mem _)
  refine ⟨a, ?_⟩
  apply sub_eq_zero.mp
  simpa using ha

/-- Coordinatewise fixed elements in the actual native period ring;
no abstract fixed-ring hypothesis is needed for the forward direction. -/
theorem paperII_bdR_fixed_coordinates {I : Type*} (x : I → BdR)
    (hx : ∀ g : Γ, ∀ i, toGp g • x i = x i) :
    ∃ a : I → localFieldOf Γ,
      ∀ i, x i = algebraMap (PadicAlgCl p) BdR (a i).val := by
  classical
  have h : ∀ i, ∃ a : localFieldOf Γ,
      x i = algebraMap (PadicAlgCl p) BdR a.val :=
    fun i => paperII_bdR_fixed_element Γ (fun g => hx g i)
  choose a ha using h
  exact ⟨a,ha⟩

end New.Period
#print axioms New.Period.tate_eq_zero_of_cyclotomicGp_twist
#print axioms New.Period.ax_mem_closure_fixedField
#print axioms New.Period.forall_smul_eq_iff_mem_localFieldOf
#print axioms New.Period.coe_mem_hodgeFil_iff
#print axioms New.Period.smul_tUnit_zpow
#print axioms New.Period.BdR.exists_sub_mem_of_smul_sub_mem
#print axioms New.Period.paperII_bdR_fixed_element

#print axioms New.Period.paperII_bdR_fixed_coordinates
