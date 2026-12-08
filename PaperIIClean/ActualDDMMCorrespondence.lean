import PaperIIClean.AssemblyToric30_33_35

/-! DDMM's additive closed discs with the centre included even when
the valuation is zero; a singleton is a cluster. The radius is
represented by a nonzero element of the rational multiplicative value
group, with additive depth its negative logarithm. This bridges the
already verified cluster arithmetic to the actual Neron model interface.
The cited DDMM reduction theorem itself is not proved here. -/
namespace PaperIIClean.Manuscript.DDMMCorrespondence
open AlgebraicGeometry CategoryTheory WithZero Polynomial
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.ToricAssembly
open scoped ValuativeRel
noncomputable section
universe u
variable {E : Type u} [Field E] [DecidableEq E] (v : Valuation E ℚᵐ⁰)

def AdditiveCluster (R C : Finset E) : Prop :=
  (∃ x ∈ R, C = {x}) ∨
  (C.Nonempty ∧ ∃ c : E, ∃ r : ℚᵐ⁰, r ≠ 0 ∧
    ∀ x : E, x ∈ C ↔ x ∈ R ∧
      (x = c ∨ -WithZero.log r ≤ -WithZero.log (v (x-c))))

/-- For a noncentral point, negative logarithms reverse the
multiplicative valuation order. At the centre the additive valuation
is infinite, so it is included separately. -/
theorem additive_disc_iff (x c : E) (r : ℚᵐ⁰) (hr : r ≠ 0) :
    (x = c ∨ -WithZero.log r ≤ -WithZero.log (v (x-c))) ↔ v (x-c) ≤ r := by
  by_cases hx : x = c
  · subst x
    simp
  · have hv : v (x-c) ≠ 0 := v.ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    rw [or_iff_right hx, neg_le_neg_iff, WithZero.log_le_log hv hr]

theorem additive_cluster_iff (R C : Finset E) :
    AdditiveCluster v R C ↔ Module34.IsCluster v R C := by
  constructor
  · rintro (⟨x,hx,rfl⟩ | ⟨hne,c,r,hr,hmem⟩)
    · refine ⟨⟨x,by simp⟩,x,0,?_⟩
      intro y
      simp only [Finset.mem_singleton, le_zero_iff, v.zero_iff, sub_eq_zero]
      exact ⟨fun h => ⟨h ▸ hx,h⟩, fun h => h.2⟩
    · refine ⟨hne,c,r,fun x => ?_⟩
      rw [hmem, additive_disc_iff v x c r hr]
  · rintro ⟨hne,c,r,hmem⟩
    by_cases hr : r = 0
    · obtain ⟨x,hx⟩ := hne
      have hxr := (hmem x).mp hx
      have hxc : x = c := by
        apply sub_eq_zero.mp
        apply v.zero_iff.mp
        exact le_zero_iff.mp (hr ▸ hxr.2)
      left
      refine ⟨x,hxr.1,?_⟩
      ext y
      constructor
      · intro hy
        have hyc : y = c := by
          apply sub_eq_zero.mp
          apply v.zero_iff.mp
          exact le_zero_iff.mp (hr ▸ ((hmem y).mp hy).2)
        exact Finset.mem_singleton.mpr (hyc.trans hxc.symm)
      · intro hy
        simpa only [Finset.mem_singleton.mp hy] using hx
    · right
      exact ⟨hne,c,r,hr,fun x => (hmem x).trans
        (and_congr_right fun _ => (additive_disc_iff v x c r hr).symm)⟩

def AdditiveChild (R P C : Finset E) : Prop :=
  AdditiveCluster v R C ∧ C ⊂ P ∧
  ∀ U : Finset E, AdditiveCluster v R U → C ⊆ U → U ⊆ P → U = C ∨ U = P

theorem additive_child_iff (R P C : Finset E) :
    AdditiveChild v R P C ↔ Module34.IsChild v R P C := by
  unfold AdditiveChild Module34.IsChild
  simp only [additive_cluster_iff]

def additiveChildren (R P : Finset E) : Finset (Finset E) := by
  classical
  exact R.powerset.filter (AdditiveChild v R P)

theorem additive_children_eq (R P : Finset E) :
    additiveChildren v R P = Module41.allChildren v R P := by
  classical
  ext C
  simp only [additiveChildren, Module41.allChildren, Finset.mem_filter,
    additive_child_iff]

/-- The exact bound transfers to DDMM's additive clusters, including
all maximal proper children, not only a selected partition. -/
theorem additive_odd_children_bound (R : Finset E)
    (h : ∀ C : Finset E, Module34.IsCluster v R C →
      ((Module41.allChildren v R C).filter (fun S => S.card % 2 = 1)).card ≤ 2) :
    ∀ C : Finset E, AdditiveCluster v R C →
      ((additiveChildren v R C).filter (fun S => S.card % 2 = 1)).card ≤ 2 := by
  intro C hC
  rw [additive_children_eq]
  exact h C ((additive_cluster_iff v R C).mp hC)

/-- Identify the actual distinct polynomial root set with any verified
root-exhaustion witness from the existing cusp theorem. -/
theorem exact_root_finset (P : E[X]) (hP : P ≠ 0) (R : Finset E)
    (h : ∀ x : E, P.eval x = 0 ↔ x ∈ R) :
    P.roots.toFinset = R := by
  ext x
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def, h]

section Reduction
variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Starting with a finite toric stage of the actual abelian variety,
the zero abelian quotient and group-scheme identification of the
Neron identity component follow from the existing exact sequence.
Only the precisely scoped zero-dimensional abelian variety theorem
is used here. The DDMM production of the stage remains open. -/
theorem actual_toric_neron_identity (H : Lemma34LiteratureInputs.{u})
    {A : AbelianVarietyData K} (T : ToricStage A) :
    T.red.abelianQuotient.dim = 0 ∧
      Nonempty (T.red.torus ≅ T.red.identity.component) := by
  have hdim := T.red.dimension_sum
  have hfull := T.fullRank
  have hz : T.red.abelianQuotient.dim = 0 := by omega
  exact ⟨hz,⟨torusGroupIsoOfUnitIso T.exactRed
    (H.zeroDimUnit 𝓀[T.E.ext.fieldType] T.red.abelianQuotient hz)⟩⟩

end Reduction
end
end PaperIIClean.Manuscript.DDMMCorrespondence
#print axioms PaperIIClean.Manuscript.DDMMCorrespondence.AdditiveCluster
#print axioms PaperIIClean.Manuscript.DDMMCorrespondence.additive_disc_iff
#print axioms PaperIIClean.Manuscript.DDMMCorrespondence.additive_cluster_iff
#print axioms PaperIIClean.Manuscript.DDMMCorrespondence.additive_child_iff
#print axioms PaperIIClean.Manuscript.DDMMCorrespondence.additive_children_eq
#print axioms PaperIIClean.Manuscript.DDMMCorrespondence.additive_odd_children_bound
#print axioms PaperIIClean.Manuscript.DDMMCorrespondence.exact_root_finset
#print axioms PaperIIClean.Manuscript.DDMMCorrespondence.actual_toric_neron_identity
