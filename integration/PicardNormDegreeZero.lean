import RelativePicardNormBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PicardDegreeZeroDivisible
import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.DegreeBaseChange

/-! Degree-zero preservation in characteristic zero via geometric
divisibility, rather than assuming the norm-degree formula. First prove
that a class divisible by every positive integer is killed by every
integer-valued homomorphism. Apply actual Pic^0 divisibility over an
algebraically closed field. Descent to arbitrary residue fields and the
actual fibre subfunctor is the next geometric step. -/
open AlgebraicGeometry CategoryTheory
namespace PaperIIExternal.RelativeNorm
noncomputable section
universe u

theorem int_hom_kills_divisible {G : Type*} [AddCommGroup G]
    (D : G →+ ℤ) (c : G)
    (hc : ∀ n : ℕ, 0 < n → ∃ x : G, n • x = c) :
    D c = 0 := by
  let n := (D c).natAbs + 1
  obtain ⟨x,hx⟩ := hc n (by dsimp [n]; omega)
  have he := congrArg D hx
  rw [map_nsmul] at he
  change (n : ℤ) * D x = D c at he
  by_contra hn
  have hx0 : D x ≠ 0 := by
    intro hz
    apply hn
    rw [hz,mul_zero] at he
    exact he.symm
  have ha := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_natCast] at ha
  have hp : 1 ≤ (D x).natAbs := by
    have hh : (D x).natAbs ≠ 0 := by
      intro h
      exact hx0 (Int.natAbs_eq_zero.mp h)
    omega
  have hle := Nat.mul_le_mul_left n hp
  rw [Nat.mul_one,ha] at hle
  dsimp [n] at hle
  omega

set_option maxHeartbeats 4000000 in
theorem picard_hom_preserves_degreeZero_algClosed {K : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    [IsProper sX] [IsProper sY] [IsCurve K sX] [Smooth sX]
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (F : X.picardGroup →+ Y.picardGroup) (c : X.picardGroup)
    (hc : Stacks.Picard.picardDegree sX hX c = 0) :
    Stacks.Picard.picardDegree sY hY (F c) = 0 := by
  apply int_hom_kills_divisible ((Stacks.Picard.picardDegree sY hY).comp F) c
  intro n hn
  exact Stacks.Picard.exists_nsmul_eq_of_picardDegree_eq_zero sX hX
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))) c hc

set_option maxHeartbeats 4000000 in
theorem canonical_norm_degreeZero_algClosed {K : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    [IsProper sX] [IsProper sY] [IsCurve K sX] [Smooth sX]
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (q : X ⟶ Y) (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank q d]
    (hd : 0 < d) (c : X.picardGroup)
    (hc : Stacks.Picard.picardDegree sX hX c = 0) :
    Stacks.Picard.picardDegree sY hY (canonicalPicardNorm q d hd c) = 0 :=
  picard_hom_preserves_degreeZero_algClosed sX sY hX hY
    (canonicalPicardNorm q d hd) c hc

end
end PaperIIExternal.RelativeNorm
#print axioms PaperIIExternal.RelativeNorm.int_hom_kills_divisible
#print axioms PaperIIExternal.RelativeNorm.picard_hom_preserves_degreeZero_algClosed
#print axioms PaperIIExternal.RelativeNorm.canonical_norm_degreeZero_algClosed
