
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! Algebraic coordinate calculations for the Euler curve and its quotient.
These identities take place in a field; they do not assert the existence of
an automorphism of a smooth projective model, a genus formula, or a Jacobian
isogeny. The exponent is written as 2*k+1 in the W-coordinate identities.
-/

namespace PaperIIClean.Module5

variable {K : Type*} [Field K]

/-- Clearing the denominator of the Euler equation. Here t denotes U^N. -/
theorem euler_quadratic_of_equation (xi x t : K) (hx : 1 - x ≠ 0)
    (h : t = x * (1 - xi * x) / (1 - x)) :
    xi * x^2 - (1 + t) * x + t = 0 := by
  have h' := (eq_div_iff hx).mp h
  linear_combination h'

/-- The quadratic equation recovers the Euler equation on its open chart. -/
theorem euler_equation_of_quadratic (xi x t : K) (hx : 1 - x ≠ 0)
    (h : xi * x^2 - (1 + t) * x + t = 0) :
    t = x * (1 - xi * x) / (1 - x) := by
  apply (eq_div_iff hx).2
  linear_combination h

/-- Completing the square in the Euler quadratic. -/
theorem euler_v_square (xi x t : K)
    (h : xi * x^2 - (1 + t) * x + t = 0) :
    (2 * xi * x - (1 + t))^2 = t^2 + 2 * (1 - 2 * xi) * t + 1 := by
  linear_combination (4 * xi) * h

/-- The x-coordinate substitution is an involution on the nonzero chart. -/
theorem inversion_x_twice (xi x : K) (hxi : xi ≠ 0) (hx : x ≠ 0) :
    1 / (xi * (1 / (xi * x))) = x := by
  field_simp [hxi, hx]

/-- The U-coordinate substitution is also an involution. -/
theorem inversion_u_twice (u : K) : (u⁻¹)⁻¹ = u := by
  exact inv_inv u

/-- The quadratic equation is preserved under x ↦ 1/(xi*x), t ↦ 1/t. -/
theorem inversion_preserves_quadratic (xi x t : K)
    (hxi : xi ≠ 0) (hx : x ≠ 0) (ht : t ≠ 0)
    (h : xi * x^2 - (1 + t) * x + t = 0) :
    xi * (1 / (xi * x))^2 - (1 + t⁻¹) * (1 / (xi * x)) + t⁻¹ = 0 := by
  calc
    _ = (xi * x^2 - (1 + t) * x + t) / (xi * x^2 * t) := by
      field_simp [hxi, hx, ht]
      ring
    _ = 0 := by rw [h, zero_div]

/-- Preservation of the Euler quadratic when t is the N-th power of U. -/
theorem inversion_preserves_euler (xi x u : K) (N : ℕ)
    (hxi : xi ≠ 0) (hx : x ≠ 0) (hu : u ≠ 0)
    (h : xi * x^2 - (1 + u^N) * x + u^N = 0) :
    xi * (1 / (xi * x))^2 - (1 + (u⁻¹)^N) * (1 / (xi * x)) + (u⁻¹)^N = 0 := by
  simpa only [inv_pow] using
    inversion_preserves_quadratic xi x (u^N) hxi hx (pow_ne_zero N hu) h

/-- Under the involution V transforms into -V/t. -/
theorem inversion_v (xi x t : K)
    (hxi : xi ≠ 0) (hx : x ≠ 0) (ht : t ≠ 0)
    (h : xi * x^2 - (1 + t) * x + t = 0) :
    2 * xi * (1 / (xi * x)) - (1 + t⁻¹) = -(2 * xi * x - (1 + t)) / t := by
  calc
    _ = -(2 * xi * x - (1 + t)) / t +
          2 * (xi * x^2 - (1 + t) * x + t) / (x * t) := by
      field_simp [hxi, hx, ht]
      ring
    _ = _ := by rw [h, mul_zero, zero_div, add_zero]

/-- Z = U + U⁻¹ is invariant. -/
theorem inversion_z (u : K) : u⁻¹ + (u⁻¹)⁻¹ = u + u⁻¹ := by
  rw [inv_inv, add_comm]

/-- U satisfies its quadratic equation over the Z-coordinate field. -/
theorem u_quadratic_over_z (u : K) (hu : u ≠ 0) :
    u^2 - (u + u⁻¹) * u + 1 = 0 := by
  field_simp [hu]
  ring

/-- (U-1)^2/U = Z-2. -/
theorem u_minus_one_square (u : K) (hu : u ≠ 0) :
    (u - 1)^2 / u = u + u⁻¹ - 2 := by
  field_simp [hu]
  ring

/-- W = V(U-1)/U^(k+1) is invariant when N = 2*k+1. -/
theorem inversion_w (u v : K) (k : ℕ) (hu : u ≠ 0) :
    (-(v / u^(2*k+1))) * (u⁻¹ - 1) / (u⁻¹)^(k+1) =
      v * (u - 1) / u^(k+1) := by
  have hb : u^k ≠ 0 := pow_ne_zero k hu
  rw [show 2*k+1 = k+k+1 by omega]
  simp only [inv_pow, pow_succ, pow_add]
  field_simp [hu, hb]
  ring

/-- The quotient equation before rewriting the power sum as D_N(Z). -/
theorem quotient_w_square (xi u v : K) (k : ℕ) (hu : u ≠ 0)
    (hv : v^2 = (u^(2*k+1))^2 + 2 * (1 - 2*xi) * u^(2*k+1) + 1) :
    (v * (u - 1) / u^(k+1))^2 =
      (u + u⁻¹ - 2) * (u^(2*k+1) + (u^(2*k+1))⁻¹ + 2 - 4*xi) := by
  rw [div_pow, mul_pow, hv]
  have hb : u^k ≠ 0 := pow_ne_zero k hu
  rw [show 2*k+1 = k+k+1 by omega]
  simp only [pow_succ, pow_add]
  field_simp [hu, hb]
  ring

/-- Recover V after adjoining U, on the chart U ≠ 0,1. -/
theorem recover_v (u v : K) (k : ℕ) (hu : u ≠ 0) (hu1 : u - 1 ≠ 0) :
    v * (u - 1) / u^(k+1) * u^(k+1) / (u - 1) = v := by
  have hb : u^(k+1) ≠ 0 := pow_ne_zero _ hu
  field_simp [hb, hu1]

/-- Recover x from V and U^N when 2*xi is nonzero. -/
theorem recover_x (xi x t : K) (h2 : (2 : K) ≠ 0) (hxi : xi ≠ 0) :
    ((2 * xi * x - (1 + t)) + 1 + t) / (2 * xi) = x := by
  apply (div_eq_iff (mul_ne_zero h2 hxi)).2
  ring

end PaperIIClean.Module5

#print axioms PaperIIClean.Module5.euler_quadratic_of_equation
#print axioms PaperIIClean.Module5.euler_equation_of_quadratic
#print axioms PaperIIClean.Module5.euler_v_square
#print axioms PaperIIClean.Module5.inversion_x_twice
#print axioms PaperIIClean.Module5.inversion_u_twice
#print axioms PaperIIClean.Module5.inversion_preserves_quadratic
#print axioms PaperIIClean.Module5.inversion_preserves_euler
#print axioms PaperIIClean.Module5.inversion_v
#print axioms PaperIIClean.Module5.inversion_z
#print axioms PaperIIClean.Module5.u_quadratic_over_z
#print axioms PaperIIClean.Module5.u_minus_one_square
#print axioms PaperIIClean.Module5.inversion_w
#print axioms PaperIIClean.Module5.quotient_w_square
#print axioms PaperIIClean.Module5.recover_v
#print axioms PaperIIClean.Module5.recover_x

/-! prop:euler. The Kummer equation on the nonzero fibre carries an
actual action by roots of unity. Multiplication is free and transitive
on each nonempty fibre; the unique quotient of any two roots lies in
the root group. The geometric normalization, ramification and
cohomological comparison remain separate. -/
namespace PaperIIClean.Manuscript.EulerCover
variable {K : Type*} [Field K]

def Fibre (N : ℕ) (r : K) := {u : K // u^N = r}

def deck (N : ℕ) (r : K) (z : K) (hz : z^N = 1)
    (u : Fibre (K := K) N r) : Fibre (K := K) N r :=
  ⟨z*u.val,by rw [mul_pow,hz,u.property,one_mul]⟩

theorem deck_transitive_unique (N : ℕ) (hN : N ≠ 0) (r : K) (hr : r ≠ 0)
    (u v : Fibre (K := K) N r) :
    ∃! z : K, z^N = 1 ∧ z*u.val = v.val := by
  have hu : u.val ≠ 0 := by
    intro h
    apply hr
    rw [← u.property,h,zero_pow hN]
  refine ⟨v.val/u.val,⟨?_,div_mul_cancel₀ _ hu⟩,?_⟩
  · rw [div_pow,v.property,u.property,div_self hr]
  · intro z hz
    exact (eq_div_iff hu).mpr hz.2

end PaperIIClean.Manuscript.EulerCover
#print axioms PaperIIClean.Manuscript.EulerCover.deck_transitive_unique


/-! Function-field part of prop:Dickson-quotient. Prove the actual
field-generation assertion for the Euler coordinates; the construction
of the normalized curve and the genus calculation remain separate. -/
namespace PaperIIClean.Manuscript.DicksonQuotient
open Polynomial
noncomputable section
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

def eulerV (xi : F) (u x : L) (k : ℕ) : L :=
  2 * algebraMap F L xi * x - (1+u^(2*k+1))

def quotientW (xi : F) (u x : L) (k : ℕ) : L :=
  eulerV xi u x k * (u-1) / u^(k+1)

def quotientField (xi : F) (u x : L) (k : ℕ) : IntermediateField F L :=
  IntermediateField.adjoin F ({u+u⁻¹, quotientW xi u x k} : Set L)

/-- Adjoining U to the field generated by Z,W recovers the entire
function field whenever U,x generate the Euler function field.
Both coordinate recovery identities are used on the actual field. -/
theorem quotient_adjoin_u_top (xi : F) (u x : L) (k : ℕ)
    (hxi : xi ≠ 0) (h2 : (2 : L) ≠ 0) (hu : u ≠ 0) (hu1 : u-1 ≠ 0)
    (hgen : IntermediateField.adjoin F ({u,x} : Set L) = ⊤) :
    IntermediateField.adjoin (quotientField xi u x k) ({u} : Set L) = ⊤ := by
  let A := quotientField xi u x k
  let B := IntermediateField.adjoin A ({u} : Set L)
  have hW : quotientW xi u x k ∈ A :=
    IntermediateField.mem_adjoin_of_mem F (by simp [quotientField])
  have hWB : quotientW xi u x k ∈ B := by
    exact B.algebraMap_mem (⟨quotientW xi u x k,hW⟩ : A)
  have huB : u ∈ B := IntermediateField.mem_adjoin_of_mem A (by simp)
  have hV : eulerV xi u x k ∈ B := by
    have h : quotientW xi u x k * u^(k+1 : ℕ) / (u-1) ∈ B :=
      B.div_mem (B.mul_mem hWB ((pow_mem huB (k+1 : ℕ))))
      (B.sub_mem huB B.one_mem)
    rw [quotientW,Module5.recover_v u (eulerV xi u x k) k hu hu1] at h
    exact h
  have hxiB : algebraMap F L xi ∈ B.restrictScalars F :=
    (B.restrictScalars F).algebraMap_mem xi
  have hxB : x ∈ B := by
    have h : (eulerV xi u x k+1+u^(2*k+1 : ℕ))/(2*algebraMap F L xi) ∈ B :=
      B.div_mem (B.add_mem (B.add_mem hV B.one_mem) ((pow_mem huB (2*k+1 : ℕ))))
        (B.mul_mem (B.natCast_mem 2) hxiB)
    rw [eulerV,Module5.recover_x _ _ _ h2
      (fun hzero => hxi ((algebraMap F L).injective (hzero.trans (map_zero _).symm)))] at h
    exact h
  have hle : IntermediateField.adjoin F ({u,x} : Set L) ≤ B.restrictScalars F := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rcases Set.mem_insert_iff.mp hy with he | he
    · subst y
      exact huB
    · have he' : y = x := Set.mem_singleton_iff.mp he
      subst y
      exact hxB
  rw [hgen] at hle
  change B = ⊤
  apply IntermediateField.restrictScalars_injective F
  rw [IntermediateField.restrictScalars_top]
  exact top_unique hle

/-- The quadratic relation over the actual quotient coordinate field. -/
theorem quotient_u_integral (xi : F) (u x : L) (k : ℕ) (hu : u ≠ 0) :
    IsIntegral (quotientField xi u x k) u := by
  let A := quotientField xi u x k
  have hz : u+u⁻¹ ∈ A :=
    IntermediateField.mem_adjoin_of_mem F (by simp [quotientField])
  let z : A := ⟨u+u⁻¹,hz⟩
  let P : A[X] := X^2-C z*X+1
  have hmonic : P.Monic := by
    dsimp [P]
    monicity <;> norm_num
  refine ⟨P,hmonic,?_⟩
  change Polynomial.eval₂ (algebraMap A L) u P = 0
  simp only [P,Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,
    Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,Polynomial.eval₂_one]
  change u^2-(u+u⁻¹)*u+1 = 0
  exact Module5.u_quadratic_over_z u hu

end
end PaperIIClean.Manuscript.DicksonQuotient
#print axioms PaperIIClean.Manuscript.DicksonQuotient.quotient_adjoin_u_top
#print axioms PaperIIClean.Manuscript.DicksonQuotient.quotient_u_integral


/-! The quadratic degree of the actual field generated by the two
quotient coordinates. No genus or Jacobian identification is assumed. -/
namespace PaperIIClean.Manuscript.DicksonQuotient
open Polynomial
noncomputable section
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem quotient_relative_degree_le_two (xi : F) (u x : L) (k : ℕ)
    (hxi : xi ≠ 0) (h2 : (2 : L) ≠ 0) (hu : u ≠ 0) (hu1 : u-1 ≠ 0)
    (hgen : IntermediateField.adjoin F ({u,x} : Set L) = ⊤) :
    Module.finrank (quotientField xi u x k) L ≤ 2 := by
  let A := quotientField xi u x k
  have htop : IntermediateField.adjoin A ({u} : Set L) = ⊤ :=
    quotient_adjoin_u_top xi u x k hxi h2 hu hu1 hgen
  let pb := PowerBasis.ofAdjoinSimpleEqTop (quotient_u_integral xi u x k hu) htop
  have hz : u+u⁻¹ ∈ A :=
    IntermediateField.mem_adjoin_of_mem F (by simp [A,quotientField])
  let z : A := ⟨u+u⁻¹,hz⟩
  let P : A[X] := X^2-C z*X+1
  have hm : P.Monic := by
    dsimp [P]
    monicity <;> norm_num
  have hP : Polynomial.aeval u P = 0 := by
    change Polynomial.eval₂ (algebraMap A L) u P = 0
    simp only [P,Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,
      Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,Polynomial.eval₂_one]
    change u^2-(u+u⁻¹)*u+1 = 0
    exact Module5.u_quadratic_over_z u hu
  have hdeg : P.natDegree = 2 := by
    dsimp [P]
    compute_degree!
  change Module.finrank A L ≤ 2
  rw [PowerBasis.finrank pb]
  change (minpoly A u).natDegree ≤ 2
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd A u hP) hm.ne_zero).trans_eq hdeg

end
end PaperIIClean.Manuscript.DicksonQuotient
#print axioms PaperIIClean.Manuscript.DicksonQuotient.quotient_relative_degree_le_two


/-! The actual two-coordinate field is the fixed field of the Euler
involution, once the involution on the ambient function field is
given. In particular the relative degree is exactly two, not merely
bounded by two. The construction of the ambient function field and
its automorphism from a normalized curve remains a separate task. -/
namespace PaperIIClean.Manuscript.DicksonQuotient
open Polynomial
noncomputable section
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem quotient_coordinates_fixed
    (xi : F) (u x : L) (k : ℕ) (c : L ≃ₐ[F] L)
    (hu : u ≠ 0) (hx : x ≠ 0) (hxi : xi ≠ 0)
    (hquad : algebraMap F L xi*x^2-(1+u^(2*k+1))*x+u^(2*k+1)=0)
    (hcu : c u = u⁻¹)
    (hcx : c x = 1/(algebraMap F L xi*x)) :
    c (u+u⁻¹) = u+u⁻¹ ∧ c (quotientW xi u x k) = quotientW xi u x k := by
  constructor
  · rw [map_add,map_inv₀,hcu,inv_inv,add_comm]
  · have hv : c (eulerV xi u x k) = -(eulerV xi u x k / u^(2*k+1)) := by
      unfold eulerV
      simp only [map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,c.commutes,hcu,hcx,inv_pow]
      have h := Module5.inversion_v (algebraMap F L xi) x (u^(2*k+1))
        (fun h => hxi ((algebraMap F L).injective (h.trans (map_zero _).symm)))
        hx (pow_ne_zero _ hu) hquad
      simpa only [neg_div] using h
    unfold quotientW
    simp only [map_div₀,map_mul,map_sub,map_pow,map_one,hcu,hv]
    exact Module5.inversion_w u (eulerV xi u x k) k hu

theorem quotient_fixed_field_of_involution
    (xi : F) (u x : L) (k : ℕ) (c : L ≃ₐ[F] L)
    (hxi : xi ≠ 0) (h2 : (2 : L) ≠ 0) (hu : u ≠ 0) (hu1 : u-1 ≠ 0)
    (hgen : IntermediateField.adjoin F ({u,x} : Set L) = ⊤)
    (hz : c (u+u⁻¹) = u+u⁻¹)
    (hw : c (quotientW xi u x k) = quotientW xi u x k)
    (hne : c u ≠ u) :
    Module.finrank (quotientField xi u x k) L = 2 ∧
      IntermediateField.fixedField (Subgroup.zpowers c) = quotientField xi u x k := by
  let A := quotientField xi u x k
  let H := Subgroup.zpowers c
  let B := IntermediateField.fixedField H
  have hfix (y : L) (hy : c y = y) : y ∈ B := by
    apply (IntermediateField.mem_fixedField_iff H y).mpr
    intro sigma hs
    have hstab : H ≤ MulAction.stabilizer (L ≃ₐ[F] L) y :=
      Subgroup.zpowers_le.mpr hy
    exact hstab hs
  have hAB : A ≤ B := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rcases Set.mem_insert_iff.mp hy with h | h
    · subst y
      exact hfix _ hz
    · have he : y = quotientW xi u x k := Set.mem_singleton_iff.mp h
      subst y
      exact hfix _ hw
  have huB : u ∉ B := by
    intro h
    exact hne ((IntermediateField.mem_fixedField_iff H u).mp h c ⟨1,by simp⟩)
  have htop := quotient_adjoin_u_top xi u x k hxi h2 hu hu1 hgen
  let pb := PowerBasis.ofAdjoinSimpleEqTop (quotient_u_integral xi u x k hu) htop
  letI : Module.Finite A L := Module.Finite.of_basis pb.basis
  have hle : Module.finrank A L ≤ 2 :=
    quotient_relative_degree_le_two xi u x k hxi h2 hu hu1 hgen
  have hpos : 0 < Module.finrank A L := Module.finrank_pos
  have hn1 : Module.finrank A L ≠ 1 := by
    intro h
    have hA := IntermediateField.finrank_eq_one_iff_eq_top.mp h
    apply huB
    apply hAB
    rw [hA]
    exact IntermediateField.mem_top
  have hd : Module.finrank A L = 2 := by omega
  let BA : IntermediateField A L :=
    { B.toSubfield with algebraMap_mem' := fun a => hAB a.property }
  letI : IsSimpleOrder (IntermediateField A L) :=
    IntermediateField.isSimpleOrder_of_finrank_prime A L (hd ▸ Nat.prime_two)
  have hBA : BA = ⊥ := by
    rcases eq_bot_or_eq_top BA with h | h
    · exact h
    · exfalso
      apply huB
      change u ∈ BA
      rw [h]
      exact IntermediateField.mem_top
  refine ⟨hd,le_antisymm ?_ hAB⟩
  intro y hy
  have hy' : y ∈ BA := hy
  rw [hBA,IntermediateField.mem_bot] at hy'
  obtain ⟨a,ha⟩ := hy'
  rw [← ha]
  exact a.property

end
end PaperIIClean.Manuscript.DicksonQuotient
#print axioms PaperIIClean.Manuscript.DicksonQuotient.quotient_coordinates_fixed
#print axioms PaperIIClean.Manuscript.DicksonQuotient.quotient_fixed_field_of_involution


/-! A scheme-level representability bridge for the eventual Jacobian.
The input must be the relative degree-zero Picard functor, with an
actual representing scheme.  The present construction is general:
it neither constructs that functor nor proves its representability. -/
namespace PaperIIClean.Manuscript.JacobianRepresentability
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
universe u
variable {K : Type u} [Field K]

def representedJacobianGroup (J : (Over (Spec (CommRingCat.of K)))) (P : (Over (Spec (CommRingCat.of K)))ᵒᵖ ⥤ GrpCat.{u})
    (h : (P ⋙ forget _).RepresentableBy J) : GrpObj J :=
  GrpObj.ofRepresentableBy J P h

theorem representedProperGroupCommutative (J : (Over (Spec (CommRingCat.of K)))) (P : (Over (Spec (CommRingCat.of K)))ᵒᵖ ⥤ GrpCat.{u})
    (h : (P ⋙ forget _).RepresentableBy J)
    [IsProper J.hom] [GeometricallyIntegral J.hom] :
    letI := representedJacobianGroup J P h
    IsCommMonObj J := by
  letI := representedJacobianGroup J P h
  exact AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral J

variable {J B : (Over (Spec (CommRingCat.of K)))} [GrpObj J] [GrpObj B]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
def representedGroupMorphism (a : yonedaGrpObj J ⟶ yonedaGrpObj B) : J ⟶ B :=
  a.app (op J) (𝟙 J)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem representedGroupMorphism_natural (a : yonedaGrpObj J ⟶ yonedaGrpObj B)
    (T : (Over (Spec (CommRingCat.of K)))) (f : T ⟶ J) :
    a.app (op T) f = f ≫ representedGroupMorphism a := by
  simpa only [Category.comp_id, representedGroupMorphism] using
    (yonedaGrp_naturality a f (𝟙 J))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem representedGroupMorphism_unique (a : yonedaGrpObj J ⟶ yonedaGrpObj B)
    (g : J ⟶ B)
    (hg : ∀ (T : (Over (Spec (CommRingCat.of K)))) (f : T ⟶ J),
      a.app (op T) f = f ≫ g) :
    representedGroupMorphism a = g := by
  have h := representedGroupMorphism_natural a J (𝟙 J)
  rw [Category.id_comp] at h
  simpa only [Category.id_comp] using h.symm.trans (hg J (𝟙 J))

end
end PaperIIClean.Manuscript.JacobianRepresentability
#print axioms PaperIIClean.Manuscript.JacobianRepresentability.representedJacobianGroup
#print axioms PaperIIClean.Manuscript.JacobianRepresentability.representedProperGroupCommutative
#print axioms PaperIIClean.Manuscript.JacobianRepresentability.representedGroupMorphism_natural
#print axioms PaperIIClean.Manuscript.JacobianRepresentability.representedGroupMorphism_unique

/-! Transport natural group homomorphisms through representability.
For the eventual relative Picard functors the isomorphisms below must
come from the actual representability witnesses.  In particular this
does not assert the existence of a Jacobian or of a norm functor. -/
namespace PaperIIClean.Manuscript.JacobianRepresentability
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
universe u
variable {K : Type u} [Field K]
variable {A B : Grp (Over (Spec (CommRingCat.of K)))}
variable {P Q : (Over (Spec (CommRingCat.of K)))ᵒᵖ ⥤ GrpCat.{u}}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def representedFunctorMorphism
    (eP : (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).obj A ≅ P)
    (eQ : (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).obj B ≅ Q)
    (a : P ⟶ Q) : A ⟶ B :=
  (yonedaGrpFullyFaithful (C := (Over (Spec (CommRingCat.of K))))).preimage (eP.hom ≫ a ≫ eQ.inv)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem representedFunctorMorphism_map
    (eP : (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).obj A ≅ P)
    (eQ : (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).obj B ≅ Q)
    (a : P ⟶ Q) :
    (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).map (representedFunctorMorphism eP eQ a) =
      eP.hom ≫ a ≫ eQ.inv :=
  (yonedaGrpFullyFaithful (C := (Over (Spec (CommRingCat.of K))))).map_preimage _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem representedFunctorMorphism_unique
    (eP : (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).obj A ≅ P)
    (eQ : (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).obj B ≅ Q)
    (a : P ⟶ Q) (f : A ⟶ B)
    (hf : (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).map f = eP.hom ≫ a ≫ eQ.inv) :
    representedFunctorMorphism eP eQ a = f := by
  apply (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).map_injective
  rw [representedFunctorMorphism_map, hf]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem representedFunctorMorphism_comp
    {D : Grp (Over (Spec (CommRingCat.of K)))} {R : (Over (Spec (CommRingCat.of K)))ᵒᵖ ⥤ GrpCat.{u}}
    (eP : (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).obj A ≅ P)
    (eQ : (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).obj B ≅ Q)
    (eR : (yonedaGrp (C := (Over (Spec (CommRingCat.of K))))).obj D ≅ R)
    (a : P ⟶ Q) (b : Q ⟶ R) :
    representedFunctorMorphism eP eR (a ≫ b) =
      representedFunctorMorphism eP eQ a ≫
        representedFunctorMorphism eQ eR b := by
  apply representedFunctorMorphism_unique
  rw [Functor.map_comp, representedFunctorMorphism_map,
    representedFunctorMorphism_map]
  simp [Category.assoc]

end
end PaperIIClean.Manuscript.JacobianRepresentability
#print axioms PaperIIClean.Manuscript.JacobianRepresentability.representedFunctorMorphism
#print axioms PaperIIClean.Manuscript.JacobianRepresentability.representedFunctorMorphism_map
#print axioms PaperIIClean.Manuscript.JacobianRepresentability.representedFunctorMorphism_unique
#print axioms PaperIIClean.Manuscript.JacobianRepresentability.representedFunctorMorphism_comp

/-! Proposition #14: identify every nonzero Euler-cover fibre with
the actual group of Nth roots as a type by choosing a fibre point.
This is the unramified-fibre calculation, not the normalized
projective curve or the etale-cohomology rank theorem. -/
namespace PaperIIClean.Manuscript.EulerCover
variable {K : Type*} [Field K]

def deckFibreEquiv (N : ℕ) (hN : N ≠ 0) (r : K) (hr : r ≠ 0)
    (u : Fibre N r) : {z : K // z^N = 1} ≃ Fibre N r where
  toFun z := deck N r z.val z.property u
  invFun v := ⟨v.val/u.val,by rw [div_pow,v.property,u.property,div_self hr]⟩
  left_inv := by
    intro z
    apply Subtype.ext
    change (z.val*u.val)/u.val = z.val
    have hu : u.val ≠ 0 := by
      intro hz
      apply hr
      rw [← u.property,hz,zero_pow hN]
    exact mul_div_cancel_right₀ _ hu
  right_inv := by
    intro v
    apply Subtype.ext
    change (v.val/u.val)*u.val = v.val
    have hu : u.val ≠ 0 := by
      intro hz
      apply hr
      rw [← u.property,hz,zero_pow hN]
    exact div_mul_cancel₀ _ hu

end PaperIIClean.Manuscript.EulerCover
#print axioms PaperIIClean.Manuscript.EulerCover.deckFibreEquiv
