import Prop15NormKernel
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Product
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! Dimension of the actual image in the Dickson Jacobian. We use the
finite surjective addition morphism, so no comparison between geometric
dimension and the dimension of a realization is assumed. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open Faltings PaperIIExternal.RelativeNorm PaperIIExternal.PrimitiveSubgroup
open PaperIIExternal.ActualRank PaperIIClean.Manuscript.ToricGeometry
open scoped CategoryTheory.MonObj
namespace PaperIIExternal.PrimitiveJacobian
noncomputable section
universe u
attribute [local instance] CategoryTheory.Hom.group
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Cancellation here requires finiteness of the old dimension. -/
theorem cancel_old_dimension (b : WithBot ℕ∞) (d h : ℕ)
    (eq : b + (h : WithBot ℕ∞) = ((d+h : ℕ) : WithBot ℕ∞)) :
    b = (d : WithBot ℕ∞) := by
  rw [Nat.cast_add] at eq
  cases b using WithBot.recBotCoe with
  | bot =>
    exact False.elim (WithBot.bot_ne_coe (a := (d : ℕ∞) + (h : ℕ∞)) eq)
  | coe b =>
    have e : b + (h : ℕ∞) = (d : ℕ∞) + (h : ℕ∞) := WithBot.coe_injective eq
    have he : b = (d : ℕ∞) :=
      le_antisymm ((ENat.add_le_add_iff_right (ENat.natCast_ne_top h)).mp e.le)
        ((ENat.add_le_add_iff_right (ENat.natCast_ne_top h)).mp e.ge)
    exact congrArg (fun x : ℕ∞ => (x : WithBot ℕ∞)) he

variable {L : Type u} [Field L] [CharZero L]

/-- The product here is the product over the ground field. -/
theorem isogeny_factor_dimension
    (B H G : Over (Spec (.of L))) [GrpObj B] [GrpObj H]
    [IsAbelianVariety L B] [IsAbelianVariety L H]
    (f : B ⊗ H ⟶ G) [IsFinite f.left] [Surjective f.left]
    (d h : ℕ) (hG : topologicalKrullDim G.left = ((d+h : ℕ) : WithBot ℕ∞))
    (hH : topologicalKrullDim H.left = (h : WithBot ℕ∞)) :
    topologicalKrullDim B.left = (d : WithBot ℕ∞) := by
  letI : IsProper B.hom := inferInstance
  letI : IsProper H.hom := inferInstance
  apply cancel_old_dimension _ d h
  calc
    _ = topologicalKrullDim B.left + topologicalKrullDim H.left := by rw [hH]
    _ = topologicalKrullDim ↑(pullback B.hom H.hom) :=
      (topologicalKrullDim_pullback L B.hom H.hom).symm
    _ = topologicalKrullDim G.left := topologicalKrullDim_eq_of_isIntegralHom_of_surjective f.left
    _ = _ := hG

/-- The same subgroup is the image, the universal abelian norm kernel,
and an isogeny complement of the given dimension. Each pair of
endomorphisms intertwining the norm induces a unique endomorphism
on this same subgroup. -/
def hasPrimitiveFactorOfDimension (a : FiniteRankJacobianInput L) (d : ℕ) : Prop :=
    letI := a.source.smoothCurve
    letI := a.target.smoothCurve
    letI := a.source.jacobian.grpObj
    letI := a.target.jacobian.grpObj
    let G : Grp (Over (Spec (.of L))) := Grp.mk a.source.jacobian.J
    let H : Grp (Over (Spec (.of L))) := Grp.mk a.target.jacobian.J
    let f := clearedProjector G H a.normMap a.pullbackMap (a.degree : ℤ)
    ∃ B : ClosedSubgroupScheme G, ∃ e : imageObject G f ≅ B.carrier.X,
      imageInclusion G f = e.hom ≫ B.ι.hom.hom ∧
      IsAbelianVariety L B.carrier.X ∧
      universalNormKernel G H a.normMap B ∧
      IsMonHom (primitiveComplementSum G H a.pullbackMap B) ∧
      IsFinite (primitiveComplementSum G H a.pullbackMap B).left ∧
      Surjective (primitiveComplementSum G H a.pullbackMap B).left ∧
      topologicalKrullDim B.carrier.X.left = (d : WithBot ℕ∞) ∧
      ∀ (U : G.X ⟶ G.X) (V : H.X ⟶ H.X) [IsMonHom U] [IsMonHom V],
        U ≫ a.normMap = a.normMap ≫ V →
        ∃! u : B.carrier.X ⟶ B.carrier.X,
          IsMonHom u ∧ u ≫ B.ι.hom.hom = B.ι.hom.hom ≫ U

theorem dimension_of_jacobian_complement (a : FiniteRankJacobianInput L) (d h : ℕ)
    (hG : letI := a.source.smoothCurve
          topologicalKrullDim a.source.jacobian.J.left = ((d+h : ℕ) : WithBot ℕ∞))
    (hH : letI := a.target.smoothCurve
          topologicalKrullDim a.target.jacobian.J.left = (h : WithBot ℕ∞)) :
    hasPrimitiveFactorOfDimension a d := by
  letI := a.source.smoothCurve
  letI := a.target.smoothCurve
  letI := a.source.jacobian.grpObj
  letI := a.target.jacobian.grpObj
  let G : Grp (Over (Spec (.of L))) := Grp.mk a.source.jacobian.J
  let H : Grp (Over (Spec (.of L))) := Grp.mk a.target.jacobian.J
  letI : IsAbelianVariety L H.X := a.target.jacobian.isAbelianVariety
  obtain ⟨B,e,he,hB,hker,hm,hf,hs⟩ := jacobian_universal_primitive_factor a
  letI : IsAbelianVariety L B.carrier.X := hB
  letI : IsFinite (primitiveComplementSum G H a.pullbackMap B).left := hf
  letI : Surjective (primitiveComplementSum G H a.pullbackMap B).left := hs
  refine ⟨B,e,he,hB,hker,hm,hf,hs,isogeny_factor_dimension B.carrier.X H.X G.X
    (primitiveComplementSum G H a.pullbackMap B) d h hG hH, ?_⟩
  intro U V hU hV hintertwine
  apply hker.2 B.carrier (B.ι.hom.hom ≫ U)
  rw [Category.assoc, hintertwine, ← Category.assoc, hker.1, MonObj.one_comp]

/-- The old map for every odd step 2k+1 has a complementary abelian
image of dimension nk. For general n this is only a one-step complement. -/
theorem odd_step_image_dimension (L : Type u) [Field L] [CharZero L]
    (n k : ℕ) (hn : Odd n) (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1) :
    let hN : Odd (n*(2*k+1)) := hn.mul (show Odd (2*k+1) from ⟨k,rfl⟩)
    let hd := dickson_odd_branch_degree L (n*(2*k+1)) xi hN
    let he := dickson_odd_branch_degree L n xi hn
    let ht := dickson_branch_separable_nonsingular L n (by obtain ⟨b,hb⟩ := hn; omega) xi h0 h1
    let hs := dickson_branch_separable_nonsingular L (n*(2*k+1))
      (Nat.mul_pos (by obtain ⟨b,hb⟩ := hn; omega) (by omega)) xi h0 h1
    hasPrimitiveFactorOfDimension
      (actualDicksonNormInput L n k ((n*(2*k+1)-1)/2) ((n-1)/2) xi hd he hs ht) (n*k) := by
  have hN : Odd (n*(2*k+1)) := hn.mul (show Odd (2*k+1) from ⟨k,rfl⟩)
  have hnpos : 0 < n := by obtain ⟨b,hb⟩ := hn; omega
  have arith : (n*(2*k+1)-1)/2 = n*k + (n-1)/2 := by
    rw [show n*(2*k+1) = 2*(n*k)+n by ring]
    omega
  refine dimension_of_jacobian_complement _ (n*k) ((n-1)/2) ?_ ?_
  · exact (dickson_odd_genus_and_dimension_nonsingular L (n*(2*k+1)) xi hN h0 h1).2.trans
      (congrArg (fun m : ℕ => (m : WithBot ℕ∞)) arith)
  · exact (dickson_odd_genus_and_dimension_nonsingular L n xi hn h0 h1).2

/-- At consecutive powers of an odd prime, including the step from
level one, the dimension of this actual factor is half the totient. -/
theorem prime_power_image_dimension (L : Type u) [Field L] [CharZero L]
    (k a : ℕ) (hp : Nat.Prime (2*k+1)) (xi : ℚ) (h0 : xi ≠ 0) (h1 : xi ≠ 1) :
    let n := (2*k+1)^a
    let hn : Odd n := (show Odd (2*k+1) from ⟨k,rfl⟩).pow
    let hN : Odd (n*(2*k+1)) := hn.mul (show Odd (2*k+1) from ⟨k,rfl⟩)
    let hd := dickson_odd_branch_degree L (n*(2*k+1)) xi hN
    let he := dickson_odd_branch_degree L n xi hn
    let ht := dickson_branch_separable_nonsingular L n (by dsimp [n]; positivity) xi h0 h1
    let hs := dickson_branch_separable_nonsingular L (n*(2*k+1)) (by dsimp [n]; positivity) xi h0 h1
    hasPrimitiveFactorOfDimension
      (actualDicksonNormInput L n k ((n*(2*k+1)-1)/2) ((n-1)/2) xi hd he hs ht)
      (Nat.totient ((2*k+1)^(a+1))/2) := by
  have hd : Nat.totient ((2*k+1)^(a+1))/2 = (2*k+1)^a*k := by
    rw [Nat.totient_prime_pow_succ hp, Nat.add_sub_cancel,
      show (2*k+1)^a * (2*k) = 2 * ((2*k+1)^a * k) by ring]
    omega
  rw [hd]
  exact odd_step_image_dimension L ((2*k+1)^a) k (show Odd (2*k+1) from ⟨k,rfl⟩).pow xi h0 h1

end
end PaperIIExternal.PrimitiveJacobian

#print axioms PaperIIExternal.PrimitiveJacobian.cancel_old_dimension
#print axioms PaperIIExternal.PrimitiveJacobian.isogeny_factor_dimension
#print axioms PaperIIExternal.PrimitiveJacobian.hasPrimitiveFactorOfDimension
#print axioms PaperIIExternal.PrimitiveJacobian.dimension_of_jacobian_complement
#print axioms PaperIIExternal.PrimitiveJacobian.odd_step_image_dimension
#print axioms PaperIIExternal.PrimitiveJacobian.prime_power_image_dimension
