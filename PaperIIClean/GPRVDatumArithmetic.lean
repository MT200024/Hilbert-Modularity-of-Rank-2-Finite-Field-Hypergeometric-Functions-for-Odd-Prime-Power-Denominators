import PaperIIClean.GPRVGenericity
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import PaperIIClean.CyclotomicDescent
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/-!
# Paper II: assembly of the arithmetic conditions for GPRV applicability

This module packages previously established, kernel-checked arithmetic results
for the shifted hypergeometric datum `(m/N, -m/N; 0, 0)`.

It does NOT establish GPRV's geometric irreducibility condition `(Irr)` or
the cyclotomic fixed-field equality, and therefore does NOT finish
manuscript lemma `lem:GPRV-applicability`.
-/

namespace PaperIIClean

/-- The *arithmetic* part of the GPRV hypotheses. This is intentionally not
named `GPRVIrr`: the geometric irreducibility theorem is still missing. -/
def Parameters.gprvArithmeticConditions (d : Parameters) : Prop :=
  ((∀ z : ℤ, d.shiftedTopA ≠ (z : ℚ)) ∧
    (∀ z : ℤ, d.shiftedTopB ≠ (z : ℚ))) ∧
  (d.shiftedTopA + d.shiftedTopB = (0 : ℚ)) ∧
  (((0 : ℚ) + 0) = (0 : ℚ)) ∧
  (Nat.lcm ((0 : ℚ) - d.shiftedTopB).den
    (Nat.lcm (d.shiftedTopB - 0).den (d.shiftedTopA - 0).den) = d.N) ∧
  (shiftedTopStabilizer d.mUnit = ({1, -1} : Set ((ZMod d.N)ˣ)))

/-- The previously verified non-overlap, zero-sum, denominator, and
stabilizer calculations together imply the arithmetic conditions. -/
theorem Parameters.gprvArithmeticConditions_proved (d : Parameters) :
    d.gprvArithmeticConditions := by
  unfold Parameters.gprvArithmeticConditions
  refine ⟨d.shiftedTop_nonintegral, ?_, ?_, d.shiftedDifferences_lcm_eq,
    d.shiftedTopStabilizer_eq⟩
  · simp [Parameters.shiftedTopB]
  · simp

end PaperIIClean

/-! Statement-level assembly for lem:GPRV-applicability (LaTeX 534).
The denominator criterion itself and the stabilizer/fixed-field calculation
are proved. The published GPRV implication from the criterion to (Irr)
is not claimed here. -/
namespace PaperIIClean.Manuscript.GPRVApplicability

theorem arithmetic_and_fixed_field (d : Parameters) [NeZero d.N]
    (F : Type*) [Field F] [Algebra ℚ F] [IsCyclotomicExtension {d.N} ℚ F] :
    d.gprvArithmeticConditions ∧
    IntermediateField.fixedField (Subgroup.zpowers (Step11.cyclotomicInversion d.N F)) =
      IntermediateField.adjoin ℚ
        ({IsCyclotomicExtension.zeta d.N ℚ F +
          (IsCyclotomicExtension.zeta d.N ℚ F)⁻¹} : Set F) ∧
    IntermediateField.adjoin ℚ
        ({(IsCyclotomicExtension.zeta d.N ℚ F)^d.m +
          ((IsCyclotomicExtension.zeta d.N ℚ F)^d.m)⁻¹} : Set F) =
      IntermediateField.adjoin ℚ
        ({IsCyclotomicExtension.zeta d.N ℚ F +
          (IsCyclotomicExtension.zeta d.N ℚ F)⁻¹} : Set F) :=
  ⟨d.gprvArithmeticConditions_proved,
    Step11.cyclotomic_fixedField d.N F,
    Module4.canonical_primitive_label_fixedField d.N F d.m d.m_coprime_N⟩

end PaperIIClean.Manuscript.GPRVApplicability
#print axioms PaperIIClean.Manuscript.GPRVApplicability.arithmetic_and_fixed_field

/-! Identify the actual Galois action with the arithmetic stabilizer
of the shifted parameter pair. This is independent of specialization.
The conductor n+2 covers every manuscript conductor N > 2. -/
namespace PaperIIClean.Manuscript.GPRVApplicability
open NumberField
noncomputable section
variable (n : ℕ) (F : Type*) [Field F] [NumberField F]
variable [IsCyclotomicExtension {n+2} ℚ F]
local instance : NeZero (n+2) := ⟨by omega⟩

theorem inversion_galois_coordinate :
    IsCyclotomicExtension.Rat.galEquivZMod (n+2) F
      (Step11.cyclotomicInversion (n+2) F) = -1 := by
  let e := IsCyclotomicExtension.Rat.galEquivZMod (n+2) F
  let z := IsCyclotomicExtension.zeta (n+2) ℚ F
  have hz : IsPrimitiveRoot z (n+2) :=
    IsCyclotomicExtension.zeta_spec (n+2) ℚ F
  let c := Step11.cyclotomicInversion (n+2) F
  have hc : c z = z⁻¹ := IsCyclotomicExtension.fromZetaAut_spec _ _
  let s := e.symm (-1)
  have hs : e s = -1 := e.apply_symm_apply _
  have hsroot := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
    (n+2) F s hz.pow_eq_one
  change s z = z ^ (e s).val.val at hsroot
  rw [hs] at hsroot
  have hv : (((-1 : (ZMod (n+2))ˣ) : ZMod (n+2))).val = n+1 := by
    change (-1 : ZMod (n+2)).val = n+1
    exact ZMod.val_neg_one (n+1)
  rw [hv] at hsroot
  have hz0 : z ≠ 0 := hz.ne_zero (by omega)
  have hzpow : z^(n+1) = z⁻¹ := by
    apply mul_right_cancel₀ hz0
    rw [← pow_succ, inv_mul_cancel₀ hz0]
    exact hz.pow_eq_one
  have hsc : s = c := Step11.cyclotomic_aut_ext hz (hsroot.trans (hzpow.trans hc.symm))
  change e c = -1
  rw [← hsc]
  exact hs

/-- The inverse image of the arithmetic parameter stabilizer consists
exactly of the identity and the actual cyclotomic inversion. -/
theorem galois_stabilizer_iff (m : (ZMod (n+2))ˣ) (s : F ≃ₐ[ℚ] F) :
    IsCyclotomicExtension.Rat.galEquivZMod (n+2) F s ∈ shiftedTopStabilizer m ↔
      s = 1 ∨ s = Step11.cyclotomicInversion (n+2) F := by
  let e := IsCyclotomicExtension.Rat.galEquivZMod (n+2) F
  let c := Step11.cyclotomicInversion (n+2) F
  have hc : e c = -1 := inversion_galois_coordinate n F
  rw [shiftedTopStabilizer_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (e s = 1 ∨ e s = -1) ↔ s = 1 ∨ s = c
  constructor
  · rintro (h | h)
    · exact Or.inl (e.injective (h.trans e.map_one.symm))
    · exact Or.inr (e.injective (h.trans hc.symm))
  · rintro (h | h)
    · exact Or.inl ((congrArg e h).trans e.map_one)
    · exact Or.inr ((congrArg e h).trans hc)

end
end PaperIIClean.Manuscript.GPRVApplicability
#print axioms PaperIIClean.Manuscript.GPRVApplicability.inversion_galois_coordinate
#print axioms PaperIIClean.Manuscript.GPRVApplicability.galois_stabilizer_iff

/-! Actual subgroup correspondence for arbitrary conductor N >= 2.
The fixed field is that of the arithmetic parameter stabilizer,
not merely the fixed field of an unrelated involution. -/
namespace PaperIIClean.Manuscript.GPRVApplicability
open NumberField
noncomputable section

theorem galois_stabilizer_iff_general (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {N} ℚ F]
    (m : (ZMod N)ˣ) (s : F ≃ₐ[ℚ] F) :
    IsCyclotomicExtension.Rat.galEquivZMod N F s ∈ shiftedTopStabilizer m ↔
      s = 1 ∨ s = Step11.cyclotomicInversion N F := by
  cases N with
  | zero => omega
  | succ N =>
    cases N with
    | zero => omega
    | succ n => exact galois_stabilizer_iff n F m s

theorem galois_stabilizer_fixed_field (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {N} ℚ F]
    (m : (ZMod N)ˣ) :
    ∃ H : Subgroup (F ≃ₐ[ℚ] F),
      (∀ s : F ≃ₐ[ℚ] F, s ∈ H ↔
        IsCyclotomicExtension.Rat.galEquivZMod N F s ∈ shiftedTopStabilizer m) ∧
      IntermediateField.fixedField H =
        IntermediateField.adjoin ℚ
          ({IsCyclotomicExtension.zeta N ℚ F +
            (IsCyclotomicExtension.zeta N ℚ F)⁻¹} : Set F) := by
  let z := IsCyclotomicExtension.zeta N ℚ F
  let c := Step11.cyclotomicInversion N F
  have hz : IsPrimitiveRoot z N := IsCyclotomicExtension.zeta_spec N ℚ F
  have hc : c z = z⁻¹ := IsCyclotomicExtension.fromZetaAut_spec _ _
  refine ⟨Subgroup.zpowers c, ?_, Step11.cyclotomic_fixedField N F⟩
  intro s
  rw [← Module4.symmetric_sum_stabilizer hz c hc]
  change s (z + z⁻¹) = z + z⁻¹ ↔
    IsCyclotomicExtension.Rat.galEquivZMod N F s ∈ shiftedTopStabilizer m
  rw [Module4.fixes_symmetric_sum_iff hz c hc s,
    galois_stabilizer_iff_general N hN F m s]

end
end PaperIIClean.Manuscript.GPRVApplicability
#print axioms PaperIIClean.Manuscript.GPRVApplicability.galois_stabilizer_fixed_field

/-! lem:odd-N-correction: prove the odd-conductor cyclotomic field
identity inside an arbitrary characteristic-zero extension of Q.
For the Jacobi character the published Frobenius evaluation and
Chebotarev density are kept as explicit inputs. -/
namespace PaperIIClean.Manuscript.OddCorrection
noncomputable section
variable {L : Type*} [Field L] [Algebra ℚ L]

theorem odd_double_root_identity (b : ℕ) (u : L)
    (hu : IsPrimitiveRoot u (2*(2*b+1))) :
    u = -((u^2)^(b+1)) := by
  have hsq : (u^(2*b+1))^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm (2*b+1) 2]
    exact hu.pow_eq_one
  have hn : u^(2*b+1) ≠ 1 :=
    hu.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hneg : u^(2*b+1) = -1 :=
    (sq_eq_one_iff.mp hsq).resolve_left hn
  have hpow : (u^2)^(b+1) = -u := by
    rw [← pow_mul,show 2*(b+1) = (2*b+1)+1 by omega,pow_succ,hneg,neg_one_mul]
  rw [hpow,neg_neg]

theorem odd_double_cyclotomic_field (b : ℕ) (u : L)
    (hu : IsPrimitiveRoot u (2*(2*b+1))) :
    IntermediateField.adjoin ℚ ({u} : Set L) =
      IntermediateField.adjoin ℚ ({u^2} : Set L) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    have hm : u^2 ∈ IntermediateField.adjoin ℚ ({u^2} : Set L) :=
      IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_singleton_iff.mpr rfl)
    have he := odd_double_root_identity b u hu
    have hmem : -((u^2)^(b+1)) ∈ IntermediateField.adjoin ℚ ({u^2} : Set L) :=
      neg_mem (pow_mem hm _)
    exact (congrArg (fun t : L => t ∈ IntermediateField.adjoin ℚ ({u^2} : Set L)) he).mpr hmem
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact pow_mem (IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_singleton_iff.mpr rfl)) _

/-- The actual exponent in the correction factor equals m. -/
theorem correction_exponent (N m : ℕ) (hN : N ≠ 0) :
    ((0 : ℚ) - (-(m : ℚ)/(N : ℚ)))*(N : ℚ) = (m : ℚ) := by
  have h : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  field_simp
  <;> ring

/-- Continuous Jacobi characters with the published trivial
Frobenius values are trivial on the dense group of comparison.
The density assertion is the explicit Chebotarev input. -/
theorem jacobi_character_trivial {G E : Type*} [Group G] [TopologicalSpace G]
    [Field E] [TopologicalSpace E] [T2Space E]
    (chi : G →* E) (hc : Continuous chi)
    (D : Set G) (hD : Dense D)
    (hF : ∀ g ∈ D, chi g = 1) : chi = 1 := by
  apply MonoidHom.ext
  intro g
  have hclosed : IsClosed {x : G | chi x = 1} :=
    isClosed_eq hc continuous_const
  have hsub : D ⊆ {x : G | chi x = 1} := hF
  have hcl := closure_minimal hsub hclosed
  have hg : g ∈ closure D := by rw [hD.closure_eq]; trivial
  exact hcl hg

end
end PaperIIClean.Manuscript.OddCorrection
#print axioms PaperIIClean.Manuscript.OddCorrection.odd_double_cyclotomic_field
#print axioms PaperIIClean.Manuscript.OddCorrection.correction_exponent
#print axioms PaperIIClean.Manuscript.OddCorrection.jacobi_character_trivial

/-! prop:normalization. The two Gauss sums are defined on the
actual finite exponent ring ZMod (q-1). Reindexing by a unit exchanges
the two numerator exponents and leaves the lower exponents zero.
The character-generator choice and identification with the published
GPRV normalization and geometric trace are separate inputs. -/
namespace PaperIIClean.Manuscript.Normalization
open scoped BigOperators
noncomputable section
variable {E : Type*} [Field E]

def gaussSum (Q : ℕ) [NeZero Q] (g v : ZMod Q → E)
    (h k : ZMod Q) : E :=
  -(1/(Q : E)) * ∑ j : ZMod Q,
    (g (j+h)*g (j+k)*g (-j)^2)/(g h*g k)*v j

/-- The actual generator change on the cyclic exponent ring. -/
theorem change_generator (Q : ℕ) [NeZero Q] (u : (ZMod Q)ˣ)
    (g v : ZMod Q → E) (h k : ZMod Q)
    (hh : (u : ZMod Q)*h = k) (hk : (u : ZMod Q)*k = h) :
    gaussSum Q (fun j => g ((u : ZMod Q)*j))
      (fun j => v ((u : ZMod Q)*j)) h k = gaussSum Q g v h k := by
  classical
  let e : ZMod Q ≃ ZMod Q :=
    { toFun := fun j => (u : ZMod Q)*j
      invFun := fun j => (↑(u⁻¹) : ZMod Q)*j
      left_inv := by
        intro j
        change (↑(u⁻¹) : ZMod Q) * ((u : ZMod Q) * j) = j
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,one_mul]
      right_inv := by
        intro j
        change (u : ZMod Q) * ((↑(u⁻¹) : ZMod Q) * j) = j
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,one_mul] }
  unfold gaussSum
  congr 1
  apply Fintype.sum_equiv e
  intro j
  change (g ((u : ZMod Q)*(j+h))*g ((u : ZMod Q)*(j+k))*
    g ((u : ZMod Q)*(-j))^2)/(g ((u : ZMod Q)*h)*g ((u : ZMod Q)*k))*
      v ((u : ZMod Q)*j) =
    (g ((u : ZMod Q)*j+h)*g ((u : ZMod Q)*j+k)*g (-((u : ZMod Q)*j))^2)/
      (g h*g k)*v ((u : ZMod Q)*j)
  rw [mul_add,mul_add,mul_neg,hh,hk]
  rw [mul_comm (g ((u : ZMod Q)*j+k)) (g ((u : ZMod Q)*j+h)),mul_comm (g k) (g h)]

/-- The two top exponents are swapped when the generator acts
by negation on the order-N subgroup, expressed by the exact
congruence (u+1)h=0 in the exponent ring. -/
theorem change_generator_opposite (Q : ℕ) [NeZero Q] (u : (ZMod Q)ˣ)
    (g v : ZMod Q → E) (h : ZMod Q)
    (hu : ((u : ZMod Q)+1)*h = 0) :
    gaussSum Q (fun j => g ((u : ZMod Q)*j))
      (fun j => v ((u : ZMod Q)*j)) h (-h) = gaussSum Q g v h (-h) := by
  have hh : (u : ZMod Q)*h = -h := by
    rw [add_mul,one_mul] at hu
    exact eq_neg_of_add_eq_zero_left hu
  apply change_generator Q u g v h (-h) hh
  rw [mul_neg,hh,neg_neg]

end
end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.change_generator
#print axioms PaperIIClean.Manuscript.Normalization.change_generator_opposite


/-! Combine the two correction factors of GPRV Definition 8.11.
The Jacobi Frobenius evaluation and Chebotarev density are explicit
literature inputs. The cyclotomic factor is identified by its kernel
on the actual doubled root; its triviality is deduced, not assumed. -/
namespace PaperIIClean.Manuscript.OddCorrection
noncomputable section
variable {L E G : Type*} [Field L] [Algebra ℚ L] [Field E]
  [Group G] [TopologicalSpace G] [TopologicalSpace E] [T2Space E]

theorem both_correction_factors_trivial
    (b m : ℕ) (u : L) (hu : IsPrimitiveRoot u (2*(2*b+1)))
    (act : G →* (L ≃ₐ[ℚ] L))
    (hbase : ∀ g, act g (u^2) = u^2)
    (jacobi kappa : G →* E) (hc : Continuous jacobi)
    (D : Set G) (hD : Dense D)
    (hJacobi : ∀ g ∈ D, jacobi g = 1)
    (hKappa : ∀ g, kappa g = 1 ↔ act g u = u) :
    jacobi = 1 ∧ kappa = 1 ∧
      (∀ g, jacobi g * (kappa g)^m = 1) := by
  have hj := jacobi_character_trivial jacobi hc D hD hJacobi
  have hk : kappa = 1 := by
    apply MonoidHom.ext
    intro g
    apply (hKappa g).mpr
    calc
      act g u = act g (-((u^2)^(b+1))) :=
        congrArg (act g) (odd_double_root_identity b u hu)
      _ = -((u^2)^(b+1)) := by rw [map_neg,map_pow,hbase]
      _ = u := (odd_double_root_identity b u hu).symm
  refine ⟨hj,hk,?_⟩
  intro g
  rw [hj,hk]
  simp

end
end PaperIIClean.Manuscript.OddCorrection
#print axioms PaperIIClean.Manuscript.OddCorrection.both_correction_factors_trivial


/-! The exact odd-N correction deduction at every coefficient place.
GPRV Lemma 9.3 supplies the norm-to-delta evaluation; c=0 is
integral, so delta=0. Definition 8.8 supplies the fixing kernel
of kappa on the doubled cyclotomic root. Neither triviality is
assumed. -/
namespace PaperIIClean.Manuscript.OddCorrection
noncomputable section
variable {L G J I : Type*} [Field L] [Algebra ℚ L]
  [Group G] [TopologicalSpace G]
variable (E : J → Type*) [∀ j, Field (E j)]
  [∀ j, TopologicalSpace (E j)] [∀ j, T2Space (E j)]

theorem odd_correction_all_places
    (b m : ℕ) (u : L) (hu : IsPrimitiveRoot u (2*(2*b+1)))
    (act : G →* (L ≃ₐ[ℚ] L)) (hbase : ∀ g, act g (u^2) = u^2)
    (jacobi kappa : ∀ j, G →* E j) (hc : ∀ j, Continuous (jacobi j))
    (fr : I → G) (norm : I → ℕ) (good : J → Set I)
    (hdense : ∀ j, Dense (fr '' good j))
    (aNonintegral : Bool)
    (hJacobi : ∀ j i, i ∈ good j →
      jacobi j (fr i) = (norm i : E j)^(if aNonintegral && false then 1 else 0 : ℕ))
    (hKappa : ∀ j g, kappa j g = 1 ↔ act g u = u) :
    ∀ j, jacobi j = 1 ∧ kappa j = 1 ∧
      (∀ g, jacobi j g * (kappa j g)^m = 1) := by
  intro j
  apply both_correction_factors_trivial b m u hu act hbase
    (jacobi j) (kappa j) (hc j) (fr '' good j) (hdense j) _ (hKappa j)
  rintro g ⟨i,hi,rfl⟩
  simpa using hJacobi j i hi

end
end PaperIIClean.Manuscript.OddCorrection
#print axioms PaperIIClean.Manuscript.OddCorrection.odd_correction_all_places

/-! Normalization of the exact paired top exponents in Proposition #5.
The unit-lifting argument is supplied by Mathlib, and inversion of the
chosen order-N character is implemented by an explicit unit of the
full exponent ring. These are arithmetic prerequisites, not a claim
that the geometric GPRV trace comparison has been certified. -/
namespace PaperIIClean.Manuscript.Normalization
open scoped BigOperators
noncomputable section
variable {E : Type*} [Field E]

theorem generator_unit_lift (Q N : ℕ) [NeZero Q] (hN : N ∣ Q)
    (a : (ZMod N)ˣ) : ∃ u : (ZMod Q)ˣ, ZMod.unitsMap hN u = a :=
  ZMod.unitsMap_surjective hN a

theorem paired_top_exponents (N d m : ℕ) [NeZero (N*d)]
    (hm : m ≤ N) :
    ((m*d : ℕ) : ZMod (N*d)) +
      (((N-m)*d : ℕ) : ZMod (N*d)) = 0 := by
  rw [← Nat.cast_add, ← Nat.add_mul, Nat.add_sub_of_le hm]
  simp

theorem inverse_generator_gauss_sum (Q : ℕ) [NeZero Q]
    (g v : ZMod Q → E) (h : ZMod Q) :
    gaussSum Q (fun j => g (-j)) (fun j => v (-j)) h (-h) =
      gaussSum Q g v h (-h) := by
  let u : (ZMod Q)ˣ := ⟨-1, -1, by simp, by simp⟩
  have hu : ((u : ZMod Q)+1)*h = 0 := by
    change (-1+1)*h = 0
    simp
  have H := change_generator_opposite Q u g v h hu
  change gaussSum Q (fun j => g ((-1 : ZMod Q)*j))
    (fun j => v ((-1 : ZMod Q)*j)) h (-h) = gaussSum Q g v h (-h) at H
  simpa only [neg_one_mul] using H

theorem inverse_generator_gauss_sum_for_parameters (N d m : ℕ)
    [NeZero (N*d)] (hm : m ≤ N) (g v : ZMod (N*d) → E) :
    gaussSum (N*d) (fun j => g (-j)) (fun j => v (-j))
      ((m*d : ℕ) : ZMod (N*d)) (((N-m)*d : ℕ) : ZMod (N*d)) =
    gaussSum (N*d) g v
      ((m*d : ℕ) : ZMod (N*d)) (((N-m)*d : ℕ) : ZMod (N*d)) := by
  have hk : (((N-m)*d : ℕ) : ZMod (N*d)) =
      -((m*d : ℕ) : ZMod (N*d)) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact paired_top_exponents N d m hm)
  rw [hk]
  exact inverse_generator_gauss_sum (N*d) g v _

end
end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.generator_unit_lift
#print axioms PaperIIClean.Manuscript.Normalization.paired_top_exponents
#print axioms PaperIIClean.Manuscript.Normalization.inverse_generator_gauss_sum
#print axioms PaperIIClean.Manuscript.Normalization.inverse_generator_gauss_sum_for_parameters

/-! Proposition #5: arbitrary admissible changes of generator, and
the actual lower Gauss factors of GPRV's normalized sum. The remaining
finite-field character identification and geometric trace comparison
must be proved on the manuscript objects. -/
namespace PaperIIClean.Manuscript.Normalization
open scoped BigOperators
variable {E : Type*} [Field E]

theorem opposite_generator_congruence (N d m : ℕ) [NeZero (N*d)]
    (u : (ZMod (N*d))ˣ)
    (hu : N ∣ (u : ZMod (N*d)).val + 1) :
    ((u : ZMod (N*d))+1)*((m*d : ℕ) : ZMod (N*d)) = 0 := by
  obtain ⟨c,hc⟩ := hu
  have hz : N*d ∣ ((u : ZMod (N*d)).val+1)*(m*d) := by
    refine ⟨c*m,?_⟩
    rw [hc]
    ring
  have hz' := (ZMod.natCast_eq_zero_iff _ (N*d)).mpr hz
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] using hz'

theorem admissible_generator_normalization (N d m : ℕ) [NeZero (N*d)]
    (hm : m ≤ N) (u : (ZMod (N*d))ˣ)
    (hu : N ∣ (u : ZMod (N*d)).val + 1)
    (g v : ZMod (N*d) → E) :
    gaussSum (N*d) (fun j => g ((u : ZMod (N*d))*j))
      (fun j => v ((u : ZMod (N*d))*j))
      ((m*d : ℕ) : ZMod (N*d)) (((N-m)*d : ℕ) : ZMod (N*d)) =
    gaussSum (N*d) g v ((m*d : ℕ) : ZMod (N*d))
      (((N-m)*d : ℕ) : ZMod (N*d)) := by
  have hk : (((N-m)*d : ℕ) : ZMod (N*d)) = -((m*d : ℕ) : ZMod (N*d)) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact paired_top_exponents N d m hm)
  rw [hk]
  exact change_generator_opposite (N*d) u g v _
    (opposite_generator_congruence N d m u hu)

theorem actual_trivial_lower_gauss_square {F : Type*} [Field F] [Fintype F]
    (psi : AddChar F E) (hpsi : psi ≠ 1) :
    (_root_.gaussSum (1 : MulChar F E) psi)^2 = 1 := by
  rw [_root_.gaussSum_one_left hpsi]
  ring

end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.opposite_generator_congruence
#print axioms PaperIIClean.Manuscript.Normalization.admissible_generator_normalization
#print axioms PaperIIClean.Manuscript.Normalization.actual_trivial_lower_gauss_square


/-! #5: actual finite-field multiplicative characters, with enough
roots of unity in the coefficient field. The comparison below is
between the sum over MulChar and the exponent-indexed sum; the GPRV
geometric trace and the prescribed residue character remain separate. -/
namespace PaperIIClean.Manuscript.Normalization
open scoped BigOperators
noncomputable section
variable {F E : Type*} [Field F] [Fintype F] [Field E]

theorem actual_character_exponent_equiv
    [HasEnoughRootsOfUnity E (Monoid.exponent Fˣ)] :
    Nonempty (Multiplicative (ZMod (Fintype.card F-1)) ≃* MulChar F E) := by
  classical
  obtain ⟨d⟩ := MulChar.mulEquiv_units F E
  have hc : Nat.card (MulChar F E) = Fintype.card F-1 := by
    rw [Nat.card_congr d.toEquiv, Nat.card_eq_fintype_card, Fintype.card_units]
  have cyc : IsCyclic (MulChar F E) := d.isCyclic.mpr inferInstance
  have e : Multiplicative (ZMod (Nat.card (MulChar F E))) ≃* MulChar F E :=
    zmodCyclicMulEquiv cyc
  rw [hc] at e
  exact ⟨e⟩

/-- Reindex the actual McCarthy-type multiplicative-character sum
using a multiplicative equivalence from the cyclic exponent ring.
The four Gauss factors are the genuine Mathlib Gauss sums. -/
theorem actual_character_sum_reindex (Q : ℕ) [NeZero Q]
    [Fintype (MulChar F E)] (e : Multiplicative (ZMod Q) ≃* MulChar F E)
    (psi : AddChar F E) (x : F) (h k : ZMod Q) :
    gaussSum Q (fun j => _root_.gaussSum (e (Multiplicative.ofAdd j)) psi)
        (fun j => (e (Multiplicative.ofAdd j)) x) h k =
      -(1/(Q : E)) * ∑ chi : MulChar F E,
        (_root_.gaussSum (chi * e (Multiplicative.ofAdd h)) psi *
          _root_.gaussSum (chi * e (Multiplicative.ofAdd k)) psi *
          (_root_.gaussSum chi⁻¹ psi)^2) /
        (_root_.gaussSum (e (Multiplicative.ofAdd h)) psi *
          _root_.gaussSum (e (Multiplicative.ofAdd k)) psi) * chi x := by
  classical
  unfold gaussSum
  congr 1
  let equiv : ZMod Q ≃ MulChar F E := e.toEquiv
  apply Fintype.sum_equiv equiv
  intro j
  change (_root_.gaussSum (e (Multiplicative.ofAdd (j+h))) psi *
    _root_.gaussSum (e (Multiplicative.ofAdd (j+k))) psi *
    (_root_.gaussSum (e (Multiplicative.ofAdd (-j))) psi)^2) /
    (_root_.gaussSum (e (Multiplicative.ofAdd h)) psi *
      _root_.gaussSum (e (Multiplicative.ofAdd k)) psi) *
    (e (Multiplicative.ofAdd j)) x =
    (_root_.gaussSum (e (Multiplicative.ofAdd j) * e (Multiplicative.ofAdd h)) psi *
      _root_.gaussSum (e (Multiplicative.ofAdd j) * e (Multiplicative.ofAdd k)) psi *
      (_root_.gaussSum (e (Multiplicative.ofAdd j))⁻¹ psi)^2) /
    (_root_.gaussSum (e (Multiplicative.ofAdd h)) psi *
      _root_.gaussSum (e (Multiplicative.ofAdd k)) psi) *
    (e (Multiplicative.ofAdd j)) x
  have hh : e (Multiplicative.ofAdd (j+h)) =
      e (Multiplicative.ofAdd j)*e (Multiplicative.ofAdd h) :=
    e.map_mul (Multiplicative.ofAdd j) (Multiplicative.ofAdd h)
  have hk : e (Multiplicative.ofAdd (j+k)) =
      e (Multiplicative.ofAdd j)*e (Multiplicative.ofAdd k) :=
    e.map_mul (Multiplicative.ofAdd j) (Multiplicative.ofAdd k)
  have hi : e (Multiplicative.ofAdd (-j)) =
      (e (Multiplicative.ofAdd j))⁻¹ := map_inv e (Multiplicative.ofAdd j)
  rw [hh,hk,hi]

end
end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.actual_character_exponent_equiv
#print axioms PaperIIClean.Manuscript.Normalization.actual_character_sum_reindex


/-! #5: align the cyclic exponent parametrization with a prescribed
actual order-N character. Use Mathlib's unit-times-divisor theorem
instead of assuming that the desired generator can be chosen. -/
namespace PaperIIClean.Manuscript.Normalization
noncomputable section
variable {F E : Type*} [Field F] [Fintype F] [Field E]

def unitExponentEquiv (Q : ℕ) (u : (ZMod Q)ˣ) : ZMod Q ≃+ ZMod Q where
  toFun x := (u : ZMod Q)*x
  invFun x := ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q)*x
  left_inv x := by
    change ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) * ((u : ZMod Q) * x) = x
    rw [← mul_assoc,Units.inv_mul,one_mul]
  right_inv x := by
    change (u : ZMod Q) * (((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) * x) = x
    rw [← mul_assoc,Units.mul_inv,one_mul]
  map_add' x y := mul_add _ _ _

theorem prescribed_character_alignment (Q N : ℕ) [NeZero Q]
    (e : Multiplicative (ZMod Q) ≃* MulChar F E)
    (chi : MulChar F E) (hchi : orderOf chi = N) :
    ∃ e' : Multiplicative (ZMod Q) ≃* MulChar F E,
      N ∣ Q ∧ e' (Multiplicative.ofAdd ((Q/N : ℕ) : ZMod Q)) = chi := by
  let a : ZMod Q := Multiplicative.toAdd (e.symm chi)
  have ha : e (Multiplicative.ofAdd a) = chi := e.apply_symm_apply chi
  obtain ⟨d,hd,u,hu,he⟩ := ZMod.eq_unit_mul_divisor a
  let U : (ZMod Q)ˣ := hu.unit
  let eu := unitExponentEquiv Q U
  have ha' : a = eu (d : ZMod Q) := by
    change a = (U : ZMod Q)*(d : ZMod Q)
    rw [IsUnit.unit_spec]
    exact he
  have ho : addOrderOf a = N := by
    change orderOf (Multiplicative.ofAdd a) = N
    rw [← e.orderOf_eq,ha,hchi]
  have hdOrder : addOrderOf (d : ZMod Q) = N := by
    rw [← eu.addOrderOf_eq,← ha',ho]
  have hdiv : Q/d = N := by
    rw [ZMod.addOrderOf_coe d (NeZero.ne Q),Nat.gcd_eq_right hd] at hdOrder
    exact hdOrder
  have hN : N ∣ Q := by
    rw [← hdiv]
    exact Nat.div_dvd_of_dvd hd
  have hd' : Q/N = d := by
    rw [← hdiv,Nat.div_div_self hd (NeZero.ne Q)]
  refine ⟨eu.toMultiplicative.trans e,hN,?_⟩
  rw [hd']
  change e (Multiplicative.ofAdd (eu (d : ZMod Q))) = chi
  rw [← ha',ha]

theorem finite_field_prescribed_character_alignment
    [HasEnoughRootsOfUnity E (Monoid.exponent Fˣ)]
    [NeZero (Fintype.card F-1)]
    (chi : MulChar F E) (N : ℕ) (hchi : orderOf chi = N) :
    ∃ e : Multiplicative (ZMod (Fintype.card F-1)) ≃* MulChar F E,
      N ∣ Fintype.card F-1 ∧
      e (Multiplicative.ofAdd (((Fintype.card F-1)/N : ℕ) :
        ZMod (Fintype.card F-1))) = chi := by
  obtain ⟨e⟩ := actual_character_exponent_equiv (F := F) (E := E)
  exact prescribed_character_alignment _ N e chi hchi

end
end PaperIIClean.Manuscript.Normalization
#print axioms PaperIIClean.Manuscript.Normalization.unitExponentEquiv
#print axioms PaperIIClean.Manuscript.Normalization.prescribed_character_alignment
#print axioms PaperIIClean.Manuscript.Normalization.finite_field_prescribed_character_alignment
