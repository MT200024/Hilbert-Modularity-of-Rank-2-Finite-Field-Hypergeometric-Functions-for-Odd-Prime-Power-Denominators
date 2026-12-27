import Prop15CyclicTransfer
import Mathlib.CategoryTheory.Equivalence
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! The actual two-generator field of the quotient, before passing
to the anti-equivalence for normal projective curves. -/
namespace PaperIIExternal.NormalizedEuler
open PaperIIExternal.DicksonQuotient
noncomputable section
universe u
set_option maxHeartbeats 5000000
variable (K : Type u) [Field K] (xi : K) (k : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))]
local notation "EE" => EulerField K xi (2*k+1)

def dicksonInvariantField : IntermediateField K EE :=
  let u := uCoordinate K xi (2*k+1)
  let v := eulerHyperellipticV K xi (2*k+1)
  IntermediateField.adjoin K ({quotientZ u, quotientW u v k} : Set EE)

local notation "DD" => dicksonInvariantField K xi k

theorem dicksonInvariantField_finiteType : Algebra.EssFiniteType K DD := by
  apply IntermediateField.essFiniteType_iff.mpr
  unfold dicksonInvariantField
  exact IntermediateField.fg_adjoin_of_finite ((Set.finite_singleton _).insert _)

variable [CharZero K]

theorem dicksonInvariantField_degree (hx : xi ≠ 0) :
    Module.finrank DD EE = 2 :=
  (actual_euler_fixed_field K xi k hx).1

private theorem trdeg_via_finite_extension (M T : Type u) [Field M] [Field T]
    [Algebra K M] [Algebra K T] [Algebra M T] [IsScalarTower K M T]
    [Module.Finite M T] : Algebra.trdeg K M = Algebra.trdeg K T := by
  letI : Algebra.IsAlgebraic M T := inferInstance
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K M
  have h : IsTranscendenceBasis K (algebraMap M T ∘ ((↑) : s → M)) :=
    hs.algebraMap_comp
  exact hs.cardinalMk_eq_trdeg.symm.trans h.cardinalMk_eq_trdeg

theorem dicksonInvariantField_trdeg (hx : xi ≠ 0) :
    Algebra.trdeg K DD = Algebra.trdeg K EE := by
  letI : Module.Finite DD EE := Module.finite_of_finrank_pos
    (by rw [dicksonInvariantField_degree K xi k hx]; decide)
  exact trdeg_via_finite_extension K DD EE

theorem dicksonInvariantField_inclusion_fixed (hx : xi ≠ 0) :
    (inversionHom K xi (2*k+1) hx).comp (dicksonInvariantField K xi k).val = (dicksonInvariantField K xi k).val := by
  apply AlgHom.ext
  intro y
  exact ((actual_euler_fixed_field K xi k hx).2.1 y.val).mpr y.property

open CategoryTheory in
/-- Transport the universal property, including uniqueness, across
an equivalence. The target object need not be in its literal image. -/
theorem quotient_universal_transport
    {C D : Type*} [Category C] [Category D] (F : C ≌ D)
    {X Q : C} (i : X ⟶ X) (q : X ⟶ Q)
    (desc : ∀ (Y : C) (f : X ⟶ Y), i ≫ f = f → ∃! g : Q ⟶ Y, q ≫ g = f)
    (Z : D) (f : F.functor.obj X ⟶ Z)
    (hf : F.functor.map i ≫ f = f) :
    ∃! g : F.functor.obj Q ⟶ Z, F.functor.map q ≫ g = f := by
  let e := F.counitIso.app Z
  let a : X ⟶ F.inverse.obj Z := F.functor.preimage (f ≫ e.inv)
  have ha : F.functor.map a = f ≫ e.inv := F.functor.map_preimage _
  have ia : i ≫ a = a := by
    apply F.functor.map_injective
    rw [Functor.map_comp,ha,← Category.assoc,hf]
  obtain ⟨b,hb,unique⟩ := desc _ a ia
  refine ⟨F.functor.map b ≫ e.hom,?_,?_⟩
  · change F.functor.map q ≫ F.functor.map b ≫ e.hom = f
    rw [← Category.assoc,← Functor.map_comp,hb,ha,Category.assoc,
        Iso.inv_hom_id,Category.comp_id]
  · intro t ht
    let v : Q ⟶ F.inverse.obj Z := F.functor.preimage (t ≫ e.inv)
    have hv : F.functor.map v = t ≫ e.inv := F.functor.map_preimage _
    have hq : q ≫ v = a := by
      apply F.functor.map_injective
      rw [Functor.map_comp,hv,ha,← Category.assoc,ht]
    rw [← unique v hq,hv,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end
end PaperIIExternal.NormalizedEuler
#print axioms PaperIIExternal.NormalizedEuler.dicksonInvariantField
#print axioms PaperIIExternal.NormalizedEuler.dicksonInvariantField_finiteType
#print axioms PaperIIExternal.NormalizedEuler.dicksonInvariantField_degree
#print axioms PaperIIExternal.NormalizedEuler.dicksonInvariantField_trdeg
#print axioms PaperIIExternal.NormalizedEuler.dicksonInvariantField_inclusion_fixed
#print axioms PaperIIExternal.NormalizedEuler.quotient_universal_transport
