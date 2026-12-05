import PaperIIClean.ActualRaynaudQuotient

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.RaynaudNaturality
open scoped TensorProduct

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000

section CompatibleRoots
variable (M : Type*) [Field M] [CharZero M] [IsAlgClosed M]
  (p : ℕ) [Fact (Nat.Prime p)]

/-- Primitive roots of order p^(n+1) admit primitive p-th roots in
the same algebraically closed field, using order divisibility. -/
theorem primitiveRoot_lift (n : ℕ) (z : M)
    (hz : IsPrimitiveRoot z (p^(n+1))) :
    ∃ w : M, IsPrimitiveRoot w (p^(n+2)) ∧ w^p = z := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hp.pos
  have htop : w^(p^(n+2)) = 1 := by
    rw [show p^(n+2) = p * p^(n+1) by rw [pow_succ, mul_comm], pow_mul, hw, hz.pow_eq_one]
  have hnot : w^(p^(n+1)) ≠ 1 := by
    intro h
    have he : z^(p^n) = 1 := by
      rw [← hw, ← pow_mul, mul_comm p (p^n), ← pow_succ, h]
    exact hz.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.ne_zero)
      (by exact Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n)) he
  have hd : orderOf w ∣ p^(n+2) := orderOf_dvd_of_pow_eq_one htop
  have hn : ¬ orderOf w ∣ p^(n+1) := by
    intro h
    exact hnot ((IsPrimitiveRoot.orderOf w).pow_eq_one_iff_dvd _ |>.2 h)
  have heq : orderOf w = p^(n+2) :=
    Nat.eq_prime_pow_of_dvd_least_prime_pow hp hn hd
  exact ⟨w, heq ▸ IsPrimitiveRoot.orderOf w, hw⟩

/-- Choose one coherent primitive-root sequence by dependent recursion.
Unlike arbitrary independent choices, the transition identity is built in. -/
def compatiblePrimitiveRoots :
    (n : ℕ) → {z : M // IsPrimitiveRoot z (p^(n+1))}
  | 0 => by
    letI : NeZero (p : M) := ⟨by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero⟩
    let h := HasEnoughRootsOfUnity.exists_primitiveRoot M p
    exact ⟨Classical.choose h, by simpa using Classical.choose_spec h⟩
  | n+1 =>
    ⟨Classical.choose (primitiveRoot_lift M p n
      (compatiblePrimitiveRoots n).val (compatiblePrimitiveRoots n).property),
      (Classical.choose_spec (primitiveRoot_lift M p n
        (compatiblePrimitiveRoots n).val (compatiblePrimitiveRoots n).property)).1⟩

theorem compatiblePrimitiveRoots_transition (n : ℕ) :
    (compatiblePrimitiveRoots M p (n+1)).val^p =
      (compatiblePrimitiveRoots M p n).val := by
  exact (Classical.choose_spec (primitiveRoot_lift M p n
    (compatiblePrimitiveRoots M p n).val (compatiblePrimitiveRoots M p n).property)).2

end CompatibleRoots

section ActualTower
variable (p : ℕ) [Fact (Nat.Prime p)]
variable {K M : Type} [Field K] [Field M] [Algebra K M] [IsGalois K M]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] M] [IsScalarTower ℚ_[p] K M]
  [CharZero M] [IsAlgClosed M]
  [∀ n : ℕ, HasEnoughRootsOfUnity M (p^n)]

/-- Use the actual Mathlib cyclotomic character and the already audited
Paper I degree computation, with primitive roots constructed above. -/
def actualCompatibleCyclotomicTower :
    CyclotomicTower p (actualLocalCyclotomicCharacter p (K := K) (M := M)) :=
  actualTowerFromPaperI p
    (fun n => (compatiblePrimitiveRoots M p n).val)
    (fun n => (compatiblePrimitiveRoots M p n).property)

end ActualTower

section TateCoordinates
variable (p : ℕ) [Fact (Nat.Prime p)]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Transport actual compatible torsion points through an additive group
equivalence. This is the functorial coordinate step used for a split
torus's points, without a second independent Tate module theory. -/
def canonicalTateEquiv (e : A ≃+ B) :
    letI := canonicalTateModule p A
    letI := canonicalTateModule p B
    Module88.TateGroup A p ≃ₗ[ℤ_[p]] Module88.TateGroup B p := by
  letI := canonicalTateModule p A
  letI := canonicalTateModule p B
  refine { canonicalIntegralMap p e.toAddMonoidHom with
    invFun := canonicalIntegralMap p e.symm.toAddMonoidHom
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    apply Subtype.ext
    funext n
    apply Subtype.ext
    exact e.symm_apply_apply (x.val n : A)
  · intro x
    apply Subtype.ext
    funext n
    apply Subtype.ext
    exact e.apply_symm_apply (x.val n : B)

end TateCoordinates
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.primitiveRoot_lift
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.compatiblePrimitiveRoots_transition
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actualCompatibleCyclotomicTower
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalTateEquiv
