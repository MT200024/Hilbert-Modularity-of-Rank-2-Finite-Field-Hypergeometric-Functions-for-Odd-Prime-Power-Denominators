import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.Perfect
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.Topology.Sheaves.MayerVietoris
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import PaperIIClean.FullBranchClosureParity
import PaperIIClean.CuspValuedCompletion
import PaperIIClean.PadicBaseCompletion
import PaperIIClean.CompletionDegreeBound
import Mathlib.FieldTheory.Separable

/-! Arithmetic bridge from rational cusp depth to the full branch polynomial
and all its closed-disc clusters in an algebraic closure of the constructed
completion. No claim about actual Jacobian reduction is made. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
noncomputable section

private def signedPerturbation {K : Type*} [Field K] (s : Bool) (x : ℚ) : K :=
  if s then -(4 * (x : K)) else 4 * (x : K)

variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (signedPerturbation (K := K) s x)
local notation "L" => (Module32.ScaleField (p^a) s z d)
local notation "q" => (Module32.primeAbove L p)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local notation "g" => (algebraMap E (AlgebraicClosure E))
local instance : CharZero E := by
  constructor
  intro m n h
  apply (Nat.cast_injective (R := K))
  apply (f).injective
  simpa only [map_natCast] using h
local instance : DecidableEq (AlgebraicClosure E) := Classical.decEq _

/-- The full polynomial in the manuscript, with xi=x at zero and xi=1-x
at one. The root set is taken in the algebraic closure. -/
def completedBranchPolynomial : E[X] :=
    (X - C 2) * (Module26.D E (p^a) + C 2 -
      C (4 * (if s then 1 - (x : E) else (x : E))))

theorem completed_signed_identity :
    Module35.fullBranchPolynomial p a s (f d) =
      completedBranchPolynomial p a s z x := by
  have hd : f d = (if s then -(4 * (x : E)) else 4 * (x : E)) := by
    have hmap (t : Bool) :
        f (signedPerturbation (K := K) t x) =
          (if t then -(4 * (x : E)) else 4 * (x : E)) := by
      have hfour : f (4 : K) = (4 : E) := map_natCast f 4
      have hxg : f (x : K) = (x : E) := map_ratCast f x
      have hmul : f (4 * (x : K)) = 4 * (x : E) :=
        ((f).map_mul _ _).trans (congrArg₂ (· * ·) hfour hxg)
      cases t
      · exact hmul
      · exact ((f).map_neg _).trans (congrArg Neg.neg hmul)
    exact hmap s
  rw [hd]
  unfold completedBranchPolynomial
  have h := Module35.signed_branch_identity (K := E) p a s
    (if s then 1 - (x : E) else (x : E))
  have harg : (if s then -(4 * (1 - (if s then 1 - (x : E) else (x : E))))
      else 4 * (if s then 1 - (x : E) else (x : E))) =
      (if s then -(4 * (x : E)) else 4 * (x : E)) := by
    split <;> simp_all
  rw [harg] at h
  exact h

/-- Complete root-set and combinatorial cluster condition for the actual
branch polynomial, not yet the DDMM reduction theorem. -/
def CompletedClusterBound : Prop :=
  ∃ A : ValuationSubring (AlgebraicClosure E),
    ∃ R : Finset (AlgebraicClosure E),
      (w).IsEquiv (A.valuation.comap g) ∧
      (∀ y : AlgebraicClosure E,
        ((completedBranchPolynomial p a s z x).map g).eval y = 0 ↔ y ∈ R) ∧
      R.card = p^a+1 ∧
      ∀ P : Finset (AlgebraicClosure E), Module34.IsCluster A.valuation R P →
        ((Module41.allChildren A.valuation R P).filter (fun C => C.card % 2 = 1)).card ≤ 2

theorem completed_cusp_cluster_bound (hz : IsPrimitiveRoot z (p^a))
    (ho : Odd p) (hx : x ≠ 0)
    (hk : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ)) :
    CompletedClusterBound p a s z x := by
  classical
  have hF : Nonempty (Module31.CuspRootFamily w p a s (f z) (f d)) :=
    Module32.completed_cusp_family p a s z x hz ho hx hk
  obtain ⟨F⟩ := hF
  have hz' : IsPrimitiveRoot (f z) (p^a) := hz.map_of_injective (f).injective
  have hpv := Module32.scale_completion_prime_log (p^a) s z d p
  have hs : Function.Surjective w := Module39.completion_valuation_surjective q
  obtain ⟨A,hA,hroots,hcard,hbound⟩ :=
    Module41.full_branch_closure_parity w p a s (f z) (f d) F hz' ho hpv hs
  refine ⟨A,Finset.image g (Module35.branchRoots w p a s (f z) (f d) F),hA,?_,hcard,hbound⟩
  intro y
  rw [← completed_signed_identity p a s z x]
  exact hroots y

/-- The arithmetic cluster bound for any prescribed extending valuation
on the algebraic closure of the actual scale completion. Only equivalence
on the completed base is required: all branch roots already lie there.
This does not assume uniqueness of the extension or the DDMM criterion. -/
theorem completed_cusp_cluster_bound_any_extension
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation (AlgebraicClosure E) Γ)
    (hu : (w).IsEquiv (u.comap g))
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (hk : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ)) :
    ∃ R : Finset (AlgebraicClosure E),
      (∀ y : AlgebraicClosure E,
        ((completedBranchPolynomial p a s z x).map g).eval y = 0 ↔ y ∈ R) ∧
      R.card = p^a+1 ∧
      ∀ P : Finset (AlgebraicClosure E), Module34.IsCluster u R P →
        ((Module41.allChildren u R P).filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  classical
  have hF : Nonempty (Module31.CuspRootFamily w p a s (f z) (f d)) :=
    Module32.completed_cusp_family p a s z x hz ho hx hk
  obtain ⟨F⟩ := hF
  have hz' : IsPrimitiveRoot (f z) (p^a) := hz.map_of_injective (f).injective
  have hpv := Module32.scale_completion_prime_log (p^a) s z d p
  have hs : Function.Surjective w := Module39.completion_valuation_surjective q
  have h2 := (Module35.fixed_root_data w p a s (f z) (f d) F hz' ho hpv).1
  have hp := Module36.full_branch_pairing w p a s (f z) (f d) F hz' ho hpv
  let R₀ := Module35.branchRoots w p a s (f z) (f d) F
  let e := Module39.valueTransport w g u hs
  have he : StrictMono e := Module39.valueTransport_strictMono w g u hs hu
  have hval : ∀ y : E, u (g y) = e (w y) := fun y =>
    (Module39.valueTransport_spec w g u hs hu y).symm
  refine ⟨Finset.image g R₀, ?_, ?_, ?_⟩
  · intro y
    rw [← completed_signed_identity p a s z x]
    rw [Module35.full_branch_extension_exhaustion w p a s (f z) (f d) F g ho.pow h2,
      Finset.mem_image]
  · rw [Finset.card_image_of_injective _ (g).injective]
    exact Module35.full_branch_card w p a s (f z) (f d) F ho.pow h2
  · intro P hP
    exact Module37.image_odd_children g w u R₀
      (Module36.branchPartner w p a s (f z) (f d) F) e he hval
      (Module36.thresholdRadius w p (2/((p : ℚ)-1))) hp.1 hp.2 hP _
      (fun C hC => (Module41.mem_allChildren u).mp hC)

/-- Arithmetic part of the deep cusp theorem for p >= 5. -/
theorem completed_deep_cluster_bound (hz : IsPrimitiveRoot z (p^a))
    (ho : Odd p) (hp : 5 ≤ p) (hx : x ≠ 0)
    (hk : 2*(a : ℚ)+1 ≤ (padicValRat p x : ℚ)) :
    CompletedClusterBound p a s z x :=
  completed_cusp_cluster_bound p a s z x hz ho hx
    (Module31.deep_general (p := p) a (padicValRat p x : ℚ) hp hk)

end

section Ternary
variable {K : Type*} [Field K] [NumberField K]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Arithmetic part of the ternary cusp theorem (the geometric application
requires a >= 2 separately). -/
theorem completed_ternary_cluster_bound (a : ℕ) (s : Bool) (z : K) (x : ℚ)
    (hz : IsPrimitiveRoot z (3^a)) (hx : x ≠ 0)
    (hk : 2*(a : ℚ)+2 ≤ (padicValRat 3 x : ℚ)) :
    CompletedClusterBound 3 a s z x :=
  completed_cusp_cluster_bound 3 a s z x hz (by decide) hx
    (Module31.deep_ternary a (padicValRat 3 x : ℚ) hk)

end Ternary
end PaperIIClean.Module42

#print axioms PaperIIClean.Module42.completed_cusp_cluster_bound_any_extension


/-! Batch C: squarefree branch and complete cluster condition on
the SAME constructed polynomial, required in the DDMM application.
Geometric genus, Jacobian and the cited DDMM comparison remain separate. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (signedPerturbation (K := K) s x)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local instance : CharZero E := by
  constructor
  intro m n h
  apply (Nat.cast_injective (R := K))
  apply (f).injective
  simpa only [map_natCast] using h


theorem completed_branch_and_cluster_data
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (hk : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ)) :
    (completedBranchPolynomial p a s z x).Monic ∧
    (completedBranchPolynomial p a s z x).natDegree = p^a+1 ∧
    (completedBranchPolynomial p a s z x).Splits ∧
    (completedBranchPolynomial p a s z x).roots.Nodup ∧
    CompletedClusterBound p a s z x := by
  classical
  have hF : Nonempty (Module31.CuspRootFamily w p a s (f z) (f d)) :=
    Module32.completed_cusp_family p a s z x hz ho hx hk
  obtain ⟨F⟩ := hF
  have hz' : IsPrimitiveRoot (f z) (p^a) := hz.map_of_injective (f).injective
  have hpv := Module32.scale_completion_prime_log (p^a) s z d p
  have h2 := (Module35.fixed_root_data w p a s (f z) (f d) F hz' ho hpv).1
  have hN : 0 < p^a := pow_pos (Fact.out : Nat.Prime p).pos _
  have hdegree := Module35.full_branch_degree (K := E) p a s (f d) hN
  have hsplit := Module35.full_branch_splits_and_nodup w p a s (f z) (f d) F ho.pow h2
  rw [completed_signed_identity p a s z x] at hdegree hsplit
  exact ⟨hdegree.1,hdegree.2,hsplit.1,hsplit.2,
    completed_cusp_cluster_bound p a s z x hz ho hx hk⟩

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.completed_branch_and_cluster_data


/-! Manuscript closure assembly for prop:twin-splitting-zero,
prop:ternary-twins and prop:terminal-strict-audit. All roots are obtained
from the actual completed Hensel construction. The comparison applies
to any embedding of this completion into a rational-valued field with
equivalent restriction and normalized prime value. Identifying such
an embedding with the prescribed local algebraic closure is separate. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
open PaperIIClean.Manuscript.CuspValuationTransport
noncomputable section
variable {K T : Type*} [Field K] [NumberField K] [Field T]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (signedPerturbation (K := K) s x)
local notation "L" => (Module32.ScaleField (p^a) s z d)
local notation "q" => (Module32.primeAbove L p)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local instance : CharZero E := by
  constructor
  intro m n h
  apply (Nat.cast_injective (R := K))
  apply (f).injective
  simpa only [map_natCast] using h

local notation "ord" => (fun (v : Valuation T ℚᵐ⁰) (t : T) => -WithZero.log (v t))
local notation "k" => (padicValRat p x : ℚ)
local notation "B" => (2/((p : ℚ)-1))
local notation "Q" => (Module31.cuspPolynomial (p^a) s (f d))

/-- Every root is accounted for in the signed polynomial at either
cusp, with exact normalized depths in the target valuation, exact
disc membership, strict separation and the extra fixed branch point. -/
theorem normalized_completed_cusp_family
    (targetEmbedding : E →+* T) (targetValuation : Valuation T ℚᵐ⁰)
    (heq : (w).IsEquiv (targetValuation.comap targetEmbedding))
    (hn : ord targetValuation (targetEmbedding (p : E)) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (hk : 2*B ≤ k-2*(a : ℚ)) :
    ∃ F : Module31.CuspRootFamily w p a s (f z) (f d),
      (∀ t : T, ((Q).map targetEmbedding).eval t = 0 ↔ ∃ l : Module31.RootLabel (p^a/2), targetEmbedding (F.roots l) = t) ∧
      (∀ i : Fin (p^a/2), ∀ b : Bool,
        ord targetValuation (targetEmbedding (F.roots (some (i,b)))-Module31.centre s (targetEmbedding (f z)) i.val) =
          (k-2*(a : ℚ)+2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)))/2 ∧
        B < ord targetValuation (targetEmbedding (F.roots (some (i,b)))-Module31.centre s (targetEmbedding (f z)) i.val)) ∧
      (∀ i : Fin (p^a/2),
        ord targetValuation (targetEmbedding (F.roots (some (i,true)))-targetEmbedding (F.roots (some (i,false)))) =
          (k-2*(a : ℚ)+2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)))/2 ∧
        B < ord targetValuation (targetEmbedding (F.roots (some (i,true)))-targetEmbedding (F.roots (some (i,false))))) ∧
      ord targetValuation (targetEmbedding (F.roots none)-Module31.endpoint T s) = k-2*(a : ℚ) ∧
      B < ord targetValuation (targetEmbedding (F.roots none)-Module31.endpoint T s) ∧
      (∀ i : Fin (p^a/2), ∀ t : T, ((Q).map targetEmbedding).eval t = 0 →
        (targetValuation (t-Module31.centre s (targetEmbedding (f z)) i.val) ≤
          targetValuation (targetEmbedding (F.roots (some (i,true)))-Module31.centre s (targetEmbedding (f z)) i.val) ↔
          t = targetEmbedding (F.roots (some (i,true))) ∨ t = targetEmbedding (F.roots (some (i,false))))) ∧
      (∀ l l' : Module31.RootLabel (p^a/2), Module31.rootBlock l ≠ Module31.rootBlock l' →
        ord targetValuation (targetEmbedding (F.roots l)-targetEmbedding (F.roots l')) ≤ B) ∧
      (∀ l : Module31.RootLabel (p^a/2), targetEmbedding (F.roots l) ≠ (2 : T)) ∧
      (s = false → ∀ l : Module31.RootLabel (p^a/2), ord targetValuation (targetEmbedding (F.roots l)-2) = 0) ∧
      (s = true → ord targetValuation (targetEmbedding (F.roots none)-2) = k-2*(a : ℚ) ∧
        ∀ i : Fin (p^a/2), ∀ b : Bool,
          ord targetValuation (targetEmbedding (F.roots (some (i,b)))-2) = 2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)) ∧
          ord targetValuation (targetEmbedding (F.roots (some (i,b)))-2) ≤ B) := by
  classical
  have hfamily : Nonempty (Module31.CuspRootFamily w p a s (f z) (f d)) :=
    Module32.completed_cusp_family p a s z x hz ho hx hk
  obtain ⟨F⟩ := hfamily
  have hz' : IsPrimitiveRoot (f z) (p^a) := hz.map_of_injective (f).injective
  have hpv := Module32.scale_completion_prime_log (p^a) s z d p
  have hs : Function.Surjective w := Module39.completion_valuation_surjective q
  have hp0 : (p : E) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hdmap : f d = (if s then -(4*(x : E)) else 4*(x : E)) := by
    have hmap (t : Bool) :
        f (signedPerturbation (K := K) t x) =
          (if t then -(4 * (x : E)) else 4 * (x : E)) := by
      have hfour : f (4 : K) = (4 : E) := map_natCast f 4
      have hxg : f (x : K) = (x : E) := map_ratCast f x
      have hmul : f (4 * (x : K)) = 4 * (x : E) :=
        ((f).map_mul _ _).trans (congrArg₂ (· * ·) hfour hxg)
      cases t
      · exact hmul
      · exact ((f).map_neg _).trans (congrArg Neg.neg hmul)
    exact hmap s
  have hd : Module25.vnorm w p (f d) = k := by
    rw [hdmap,Module31.signed_perturbation_order w p s (x : E)
      (Rat.cast_ne_zero.mpr hx) ho hpv]
    exact Module32.scale_completion_rat_order (p^a) s z d p x hx
  have h0 : f d ≠ 0 := by
    rw [hdmap]
    cases s
    · exact mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr hx)
    · exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr hx))
  have hd' : ord targetValuation (targetEmbedding (f d)) = k :=
    (normalized_depth_transport w targetEmbedding targetValuation heq hs (p : E) (f d) h0 hp0 hpv hn).trans hd
  have hC (i : Fin (p^a/2)) :
      2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)) = Module31.centreDepth w p (f z) i.val := by
    obtain ⟨hi,hh⟩ := Module28.half_index (ho.pow : Odd (p^a))
      (Finset.mem_range.mpr i.isLt)
    have hne : (1-(f z)^(i.val+1) : E) ≠ 0 :=
      sub_ne_zero.mpr (Module25.indexed_root_ne_one hz' hi hh).symm
    have ht := normalized_depth_transport w targetEmbedding targetValuation heq hs (p : E)
      (1-(f z)^(i.val+1)) hne hp0 hpv hn
    have h := congrArg (fun t : ℚ => 2*t) ht
    simpa only [Module31.centreDepth,Module25.vnorm,map_sub,map_one,map_pow] using h
  have h2 := (Module35.fixed_root_data w p a s (f z) (f d) F hz' ho hpv).1
  have ht := root_family_depths w targetEmbedding targetValuation p a s (f z) (f d) F hz' ho h0 heq hs hpv hn
  have hf := root_family_fixed_depth w targetEmbedding targetValuation p a s (f z) (f d) F hz' ho heq hs hpv hn
  have hdeep (i : Fin (p^a/2)) (b : Bool) :
      B < (k-2*(a : ℚ)+2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)))/2 := by
    rw [hC]
    have h := F.deep (some (i,b))
    change B < Module25.vnorm w p (F.roots (some (i,b))-Module31.centre s (f z) i.val) at h
    rw [F.twin_depth i b,hd] at h
    exact h
  have hexhaust (t : T) :
      ((Q).map targetEmbedding).eval t = 0 ↔ ∃ l : Module31.RootLabel (p^a/2), targetEmbedding (F.roots l) = t :=
    root_family_extension_exhaustion w targetEmbedding p a s (f z) (f d) F ho.pow h2 t
  have htwin (i : Fin (p^a/2)) (b : Bool) :
      ord targetValuation (targetEmbedding (F.roots (some (i,b)))-Module31.centre s (targetEmbedding (f z)) i.val) =
        (k-2*(a : ℚ)+2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)))/2 := by
    simpa only [hd'] using ht.1 i b
  have hpair (i : Fin (p^a/2)) :
      ord targetValuation (targetEmbedding (F.roots (some (i,true)))-targetEmbedding (F.roots (some (i,false)))) =
        (k-2*(a : ℚ)+2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)))/2 := by
    simpa only [hd'] using ht.2.1 i
  have hsimple : ord targetValuation (targetEmbedding (F.roots none)-Module31.endpoint T s) = k-2*(a : ℚ) := by
    simpa only [hd'] using ht.2.2
  have hsimpledeep : B < ord targetValuation (targetEmbedding (F.roots none)-Module31.endpoint T s) := by
    have h := F.deep none
    change B < Module25.vnorm w p (F.roots none-Module31.endpoint E s) at h
    rw [F.simple_depth,hd] at h
    rw [hsimple]
    exact h
  have hdisc (i : Fin (p^a/2)) (t : T) (hroot : ((Q).map targetEmbedding).eval t = 0) :
      targetValuation (t-Module31.centre s (targetEmbedding (f z)) i.val) ≤
        targetValuation (targetEmbedding (F.roots (some (i,true)))-Module31.centre s (targetEmbedding (f z)) i.val) ↔
        t = targetEmbedding (F.roots (some (i,true))) ∨ t = targetEmbedding (F.roots (some (i,false))) := by
    constructor
    · exact fun h =>
        root_family_twin_disc w targetEmbedding targetValuation p a s (f z) (f d) F ho.pow h2 heq i t hroot h
    · intro h
      rcases h with he | he
      · rw [he]
      · rw [he]
        let y₀ : T := targetEmbedding (F.roots (some (i,false))) -
          Module31.centre s (targetEmbedding (f z)) i.val
        let y₁ : T := targetEmbedding (F.roots (some (i,true))) -
          Module31.centre s (targetEmbedding (f z)) i.val
        change targetValuation y₀ ≤ targetValuation y₁
        have hne (b : Bool) :
            targetEmbedding (F.roots (some (i,b))) -
              Module31.centre s (targetEmbedding (f z)) i.val ≠ 0 := by
          apply sub_ne_zero.mpr
          intro h
          apply F.displacement_ne (some (i,b))
          exact targetEmbedding.injective
            (h.trans (Module31.centre_map targetEmbedding s (f z) i.val).symm)
        have hlog : WithZero.log (targetValuation y₀) =
            WithZero.log (targetValuation y₁) :=
          neg_injective ((htwin i false).trans (htwin i true).symm)
        have hval : targetValuation y₀ = targetValuation y₁ := calc
          _ = WithZero.exp (WithZero.log (targetValuation y₀)) :=
            (WithZero.exp_log (targetValuation.ne_zero_iff.mpr (hne false))).symm
          _ = WithZero.exp (WithZero.log (targetValuation y₁)) :=
            congrArg WithZero.exp hlog
          _ = _ := WithZero.exp_log (targetValuation.ne_zero_iff.mpr (hne true))
        exact le_of_eq hval
  have hcross (l l' : Module31.RootLabel (p^a/2)) (hl : Module31.rootBlock l ≠ Module31.rootBlock l') :
      ord targetValuation (targetEmbedding (F.roots l)-targetEmbedding (F.roots l')) ≤ B :=
    root_family_cross_depth w targetEmbedding targetValuation p a s (f z) (f d) F heq hs hpv hn l l' hl
  have hpos (hsign : s = true) :
      ord targetValuation (targetEmbedding (F.roots none)-2) = k-2*(a : ℚ) ∧
      ∀ i : Fin (p^a/2), ∀ b : Bool,
        ord targetValuation (targetEmbedding (F.roots (some (i,b)))-2) = 2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)) ∧
        ord targetValuation (targetEmbedding (F.roots (some (i,b)))-2) ≤ B := by
    obtain ⟨hfirst,hrest⟩ := hf.2.2 hsign
    refine ⟨hfirst.trans (by rw [hd]),?_⟩
    intro i b
    have hb := Module31.offset_data w p a hz' ho.pow (Finset.mem_range.mpr i.isLt) hpv s
    exact ⟨(hrest i b).trans (hC i).symm,(hrest i b).trans_le hb.2.2⟩
  exact ⟨F,hexhaust,
    fun i b => ⟨htwin i b,(htwin i b).symm ▸ hdeep i b⟩,
    fun i => ⟨hpair i,(hpair i).symm ▸ hdeep i true⟩,
    hsimple,hsimpledeep,hdisc,hcross,hf.1,hf.2.1,hpos⟩

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.normalized_completed_cusp_family


/-! Assemble the existing local completion, root exhaustion and
cluster parity in the actual algebraic closure of Q_p. This removes
the ambient-field existence obligation; the rational normalization
and identification with a prescribed valuation still require proof. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (signedPerturbation (K := K) s x)
local notation "L" => (Module32.ScaleField (p^a) s z d)
local notation "q" => (Module32.primeAbove L p)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local notation "T" => (AlgebraicClosure ℚ_[p])
local instance : CharZero E := by
  constructor
  intro m n h
  apply (Nat.cast_injective (R := K))
  apply (f).injective
  simpa only [map_natCast] using h

theorem padic_closure_branch_and_clusters
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (hk : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ)) :
    ∃ (g : E →+* T) (A : ValuationSubring T) (R : Finset T),
      (w).IsEquiv (A.valuation.comap g) ∧
      (∀ y : T, ((completedBranchPolynomial p a s z x).map g).eval y = 0 ↔ y ∈ R) ∧
      R.card = p^a+1 ∧
      ∀ P : Finset T, Module34.IsCluster A.valuation R P →
        ((Module41.allChildren A.valuation R P).filter (fun C => C.card % 2 = 1)).card ≤ 2 := by
  classical
  let pp : Nat.Primes := ⟨p,Fact.out⟩
  letI : (q).asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
    Module32.primeAbove_liesOver L p
  obtain ⟨g,_,_⟩ := Module38.completion_ring_embedding_in_padic_closure q pp
  obtain ⟨A,hA⟩ := Module39.exists_extension_ring w g
  have hF : Nonempty (Module31.CuspRootFamily w p a s (f z) (f d)) :=
    Module32.completed_cusp_family p a s z x hz ho hx hk
  obtain ⟨F⟩ := hF
  have hz' : IsPrimitiveRoot (f z) (p^a) := hz.map_of_injective (f).injective
  have hpv := Module32.scale_completion_prime_log (p^a) s z d p
  have hs : Function.Surjective w := Module39.completion_valuation_surjective q
  have h2 := (Module35.fixed_root_data w p a s (f z) (f d) F hz' ho hpv).1
  have hp := Module36.full_branch_pairing w p a s (f z) (f d) F hz' ho hpv
  let R₀ := Module35.branchRoots w p a s (f z) (f d) F
  let e := Module39.valueTransport w g A.valuation hs
  have he : StrictMono e := Module39.valueTransport_strictMono w g A.valuation hs hA
  have hval : ∀ y : E, A.valuation (g y) = e (w y) :=
    fun y => (Module39.valueTransport_spec w g A.valuation hs hA y).symm
  refine ⟨g,A,Finset.image g R₀,hA,?_,?_,?_⟩
  · intro y
    rw [← completed_signed_identity p a s z x]
    rw [Module35.full_branch_extension_exhaustion w p a s (f z) (f d) F g ho.pow h2,
      Finset.mem_image]
  · rw [Finset.card_image_of_injective _ g.injective]
    exact Module35.full_branch_card w p a s (f z) (f d) F ho.pow h2
  · intro P hP
    exact Module37.image_odd_children g w A.valuation R₀
      (Module36.branchPartner w p a s (f z) (f d) F) e he hval
      (Module36.thresholdRadius w p (2/((p : ℚ)-1))) hp.1 hp.2 hP _
      (fun C hC => (Module41.mem_allChildren A.valuation).mp hC)

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.padic_closure_branch_and_clusters


/-! DDMM arithmetic on the actual branch equation. Work with the
polynomial over the specified p-adic algebraic closure, independent
of the sign of the auxiliary cusp completion. The geometric genus
and Neron special fibre are not modeled by a numerical proxy. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
noncomputable section

def manuscriptBranch (T : Type*) [Field T] (N : ℕ) (xi : ℚ) : T[X] :=
  (X - C 2) * (Module26.D T N + C 2 - C (4 * (xi : T)))

theorem manuscriptBranch_map {E T : Type*} [Field E] [Field T]
    [CharZero E] [CharZero T] (g : E →+* T) (N : ℕ) (xi : ℚ) :
    (manuscriptBranch E N xi).map g = manuscriptBranch T N xi := by
  have hD : (Module26.D E N).map g = Module26.D T N := by
    unfold Module26.D
    rw [Polynomial.map_map, RingHom.ext_int (g.comp (Int.castRingHom E)) (Int.castRingHom T)]
  unfold manuscriptBranch
  simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_X,Polynomial.map_C,hD,Polynomial.map_ofNat,map_ofNat,map_mul,map_ratCast]

variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (signedPerturbation (K := K) s x)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local notation "T" => (AlgebraicClosure ℚ_[p])
private def cuspParameter (s : Bool) (x : ℚ) : ℚ := if s then 1-x else x
local notation "P" => (manuscriptBranch T (p^a) (cuspParameter s x))
local instance : CharZero E := by
  constructor
  intro m n h
  apply (Nat.cast_injective (R := K))
  apply (f).injective
  simpa only [map_natCast] using h

theorem completedBranch_map_to_manuscript (g : E →+* T) :
    (completedBranchPolynomial p a s z x).map g = P := by
  have he : completedBranchPolynomial p a s z x =
      manuscriptBranch E (p^a) (cuspParameter s x) := by
    have hcast (t : Bool) :
        (if t then 1 - (x : E) else (x : E)) = ((cuspParameter t x : ℚ) : E) := by
      cases t <;> simp [cuspParameter,Rat.cast_sub]
    unfold completedBranchPolynomial manuscriptBranch
    rw [hcast s]
  rw [he,manuscriptBranch_map]

/-- The exact equation (not an auxiliary signed polynomial) is monic,
separable and has all finite branch points in the p-adic closure. Its
root set satisfies the full odd-child bound for the extending valuation. -/
theorem manuscript_branch_ddmm_data
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (hN : 5 ≤ p^a)
    (hk : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ)) :
    (P).Monic ∧ (P).Separable ∧
    (P).natDegree = p^a+1 ∧
    ∃ (g : E →+* T) (A : ValuationSubring T) (R : Finset T),
      (w).IsEquiv (A.valuation.comap g) ∧
      (∀ y : T, (P).eval y = 0 ↔ y ∈ R) ∧ R.card = p^a+1 ∧
      (∀ C : Finset T, Module34.IsCluster A.valuation R C →
        ((Module41.allChildren A.valuation R C).filter (fun S => S.card % 2 = 1)).card ≤ 2) ∧
      ∃ genus : ℕ, 2 ≤ genus ∧ (P).natDegree = 2*genus+2 := by
  classical
  obtain ⟨hm,hd,hs,hn,_⟩ := completed_branch_and_cluster_data p a s z x hz ho hx hk
  obtain ⟨g,A,R,hA,hr,hcard,hpar⟩ := padic_closure_branch_and_clusters p a s z x hz ho hx hk
  have hmap := completedBranch_map_to_manuscript p a s z x g
  have hsep : (completedBranchPolynomial p a s z x).Separable :=
    (Polynomial.nodup_roots_iff_of_splits hm.ne_zero hs).mp hn
  have hdeg : (P).natDegree = p^a+1 := by
    rw [← hmap,Polynomial.natDegree_map_eq_of_injective g.injective,hd]
  refine ⟨hmap ▸ hm.map g,hmap ▸ hsep.map,hdeg,g,A,R,hA,?_,hcard,hpar,?_⟩
  · intro y
    rw [← hmap]
    exact hr y
  · obtain ⟨genus,hgenus⟩ := (ho.pow : Odd (p^a))
    exact ⟨genus,by omega,by omega⟩

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.manuscript_branch_ddmm_data


/-! The three remaining cusp manuscript statements share one
normalized root family. Specialize its strict depth bounds to the
large prime and ternary hypotheses, for either signed cusp.
The target valuation and its equivalence to the completed valuation
are explicit; a prescribed embedding into the local algebraic closure
still needs its valuation compatibility checked. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
open PaperIIClean.Manuscript.CuspValuationTransport
noncomputable section
variable {K T : Type*} [Field K] [NumberField K] [Field T]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (signedPerturbation (K := K) s x)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local notation "ord" => (fun (v : Valuation T ℚᵐ⁰) (t : T) => -WithZero.log (v t))
local notation "k" => (padicValRat p x : ℚ)
local notation "B" => (2/((p : ℚ)-1))
local notation "Q" => (Module31.cuspPolynomial (p^a) s (f d))

/-- Both terminal depth conditions, with the exact depths of the
constructed roots rather than just formal rational inequalities.
Distinctness, exhaustion, the twin-disc criterion and separation of
all blocks are proved using the common normalized family. -/
theorem signed_terminal_root_audit
    (targetEmbedding : E →+* T) (targetValuation : Valuation T ℚᵐ⁰)
    (heq : (w).IsEquiv (targetValuation.comap targetEmbedding)) (hn : ord targetValuation (targetEmbedding (p : E)) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (hcase : (5 ≤ p ∧ 2*(a : ℚ)+1 ≤ k) ∨
      (p = 3 ∧ 2 ≤ a ∧ 2*(a : ℚ)+2 ≤ k)) :
    ∃ r : Module31.RootLabel (p^a/2) → T,
      Function.Injective r ∧
      (∀ t : T, ((Q).map targetEmbedding).eval t = 0 ↔ ∃ l, r l = t) ∧
      (∀ i : Fin (p^a/2), ∀ b : Bool,
        ord targetValuation (r (some (i,b))-Module31.centre s (targetEmbedding (f z)) i.val) =
          (k-2*(a : ℚ)+2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)))/2 ∧
        B < ord targetValuation (r (some (i,b))-Module31.centre s (targetEmbedding (f z)) i.val)) ∧
      (∀ i : Fin (p^a/2),
        ord targetValuation (r (some (i,true))-r (some (i,false))) =
          (k-2*(a : ℚ)+2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)))/2 ∧
        B < ord targetValuation (r (some (i,true))-r (some (i,false)))) ∧
      ord targetValuation (r none-Module31.endpoint T s) = k-2*(a : ℚ) ∧
      1 ≤ ord targetValuation (r none-Module31.endpoint T s) ∧
      B < ord targetValuation (r none-Module31.endpoint T s) ∧
      (p = 3 → 2 ≤ ord targetValuation (r none-Module31.endpoint T s)) ∧
      (∀ i : Fin (p^a/2), ∀ t : T, ((Q).map targetEmbedding).eval t = 0 →
        (targetValuation (t-Module31.centre s (targetEmbedding (f z)) i.val) ≤
          targetValuation (r (some (i,true))-Module31.centre s (targetEmbedding (f z)) i.val) ↔
          t = r (some (i,true)) ∨ t = r (some (i,false)))) ∧
      (∀ l l' : Module31.RootLabel (p^a/2), Module31.rootBlock l ≠ Module31.rootBlock l' →
        ord targetValuation (r l-r l') ≤ B) ∧
      (∀ l : Module31.RootLabel (p^a/2), r l ≠ (2 : T)) ∧
      (s = false → ∀ l : Module31.RootLabel (p^a/2), ord targetValuation (r l-2) = 0) ∧
      (s = true → ord targetValuation (r none-2) = k-2*(a : ℚ) ∧
        ∀ i : Fin (p^a/2), ∀ b : Bool,
          ord targetValuation (r (some (i,b))-2) = 2*ord targetValuation (1-(targetEmbedding (f z))^(i.val+1)) ∧
          ord targetValuation (r (some (i,b))-2) ≤ B) := by
  have hk : 2*B ≤ k-2*(a : ℚ) := by
    rcases hcase with ⟨hp,h⟩ | ⟨hp,_,h⟩
    · exact Module31.deep_general (p := p) a k hp h
    · have hb : B = 1 := by rw [hp]; norm_num
      rw [hb]
      linarith
  have h1 : 1 ≤ k-2*(a : ℚ) := by
    rcases hcase with ⟨_,h⟩ | ⟨_,_,h⟩ <;> linarith
  have h3 : p = 3 → 2 ≤ k-2*(a : ℚ) := by
    intro hp
    rcases hcase with ⟨hp5,_⟩ | ⟨_,_,h⟩
    · omega
    · linarith
  obtain ⟨F,hr,ht,hpair,hs,hd,hdisc,hcross,hne,hneg,hpos⟩ :=
    normalized_completed_cusp_family p a s z x targetEmbedding targetValuation heq hn hz ho hx hk
  refine ⟨fun l => targetEmbedding (F.roots l),targetEmbedding.injective.comp F.injective,hr,ht,hpair,hs,?_,hd,?_,
    hdisc,hcross,hne,hneg,hpos⟩
  · rw [hs]
    exact h1
  · intro hp
    rw [hs]
    exact h3 hp

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.signed_terminal_root_audit


/-! Diagnostic only: report the source of a rejected elaborated proof,
without bypassing the strict axiom audit. No proof is supplied here. -/
set_option pp.sorrySource true in
run_cmd Lean.Elab.Command.liftTermElabM do
  for n in [``PaperIIClean.Module42.normalized_completed_cusp_family,
      ``PaperIIClean.Module42.signed_terminal_root_audit] do
    let ci ← Lean.getConstInfo n
    Lean.Meta.forEachSorryM ci.type fun e => do
      Lean.logInfo m!"CUSPAUDIT TYPE {n}: {← Lean.Meta.ppExpr e}"
    if let some v := ci.value? then
      Lean.Meta.forEachSorryM v fun e => do
        Lean.logInfo m!"CUSPAUDIT PROOF {n}: {← Lean.Meta.ppExpr e}"


/-! Apply the verified branch arithmetic to the exact disjunction of
cusp conditions in thm:deep-toric and thm:ternary-toric. The branch
polynomial is independent of the auxiliary completion and sign.
The geometric DDMM theorem has not been replaced by a numerical proxy. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (z : K) (xi : ℚ)
local notation "T" => (AlgebraicClosure ℚ_[p])
local notation "P" => (manuscriptBranch T (p^a) xi)

theorem ddmm_two_cusp_arithmetic
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    (hxi : xi ≠ 0) (hxi1 : xi ≠ 1) (hN : 5 ≤ p^a)
    (hcase : (5 ≤ p ∧
      (2*(a : ℚ)+1 ≤ (padicValRat p xi : ℚ) ∨
       2*(a : ℚ)+1 ≤ (padicValRat p (1-xi) : ℚ))) ∨
      (p = 3 ∧ 2 ≤ a ∧
      (2*(a : ℚ)+2 ≤ (padicValRat p xi : ℚ) ∨
       2*(a : ℚ)+2 ≤ (padicValRat p (1-xi) : ℚ)))) :
    (P).Monic ∧ (P).Separable ∧ (P).natDegree = p^a+1 ∧
    ∃ (A : ValuationSubring T) (R : Finset T),
      (∀ y : T, (P).eval y = 0 ↔ y ∈ R) ∧ R.card = p^a+1 ∧
      (∀ C : Finset T, Module34.IsCluster A.valuation R C →
        ((Module41.allChildren A.valuation R C).filter (fun S => S.card % 2 = 1)).card ≤ 2) ∧
      ∃ genus : ℕ, 2 ≤ genus ∧ (P).natDegree = 2*genus+2 := by
  have hdepth : ∀ x : ℚ,
      ((5 ≤ p ∧ 2*(a : ℚ)+1 ≤ (padicValRat p x : ℚ)) ∨
        (p = 3 ∧ 2*(a : ℚ)+2 ≤ (padicValRat p x : ℚ))) →
      2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ) := by
    intro x h
    rcases h with ⟨hp,hk⟩ | ⟨hp,hk⟩
    · exact Module31.deep_general (p := p) a _ hp hk
    · subst p
      exact Module31.deep_ternary a _ hk
  have hdisj :
      2*(2/((p : ℚ)-1)) ≤ (padicValRat p xi : ℚ)-2*(a : ℚ) ∨
      2*(2/((p : ℚ)-1)) ≤ (padicValRat p (1-xi) : ℚ)-2*(a : ℚ) := by
    rcases hcase with ⟨hp,h | h⟩ | ⟨hp,_,h | h⟩
    · exact Or.inl (hdepth xi (Or.inl ⟨hp,h⟩))
    · exact Or.inr (hdepth (1-xi) (Or.inl ⟨hp,h⟩))
    · exact Or.inl (hdepth xi (Or.inr ⟨hp,h⟩))
    · exact Or.inr (hdepth (1-xi) (Or.inr ⟨hp,h⟩))
  rcases hdisj with hk | hk
  · obtain ⟨hm,hs,hd,g,A,R,_,hr,hc,hpar,hgen⟩ :=
      manuscript_branch_ddmm_data p a false z xi hz ho hxi hN hk
    exact ⟨hm,hs,hd,A,R,hr,hc,hpar,hgen⟩
  · have hx : 1-xi ≠ 0 := sub_ne_zero.mpr (Ne.symm hxi1)
    have hparam : cuspParameter true (1-xi) = xi := by
      simp [cuspParameter]
    obtain ⟨hm,hs,hd,g,A,R,_,hr,hc,hpar,hgen⟩ :=
      manuscript_branch_ddmm_data p a true z (1-xi) hz ho hx hN hk
    rw [hparam] at hm hs hd hr hgen
    exact ⟨hm,hs,hd,A,R,hr,hc,hpar,hgen⟩

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.ddmm_two_cusp_arithmetic


/-! Eliminate the normalized target-existence obligation in the
actual finite completion itself. This verifies the terminal estimate
on the constructed roots with v(p)=1, not merely on formal numbers.
Compatibility with a separately prescribed valuation on the algebraic
closure remains a distinct extension/uniqueness argument. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
open PaperIIClean.Manuscript.CuspValuationTransport
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (signedPerturbation (K := K) s x)
local notation "L" => (Module32.ScaleField (p^a) s z d)
local notation "q" => (Module32.primeAbove L p)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local notation "k" => (padicValRat p x : ℚ)
local notation "B" => (2/((p : ℚ)-1))

theorem terminal_twins_in_actual_completion
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (hcase : (5 ≤ p ∧ 2*(a : ℚ)+1 ≤ k) ∨
      (p = 3 ∧ 2 ≤ a ∧ 2*(a : ℚ)+2 ≤ k)) :
    ∃ (v : Valuation E ℚᵐ⁰) (r : Module31.RootLabel (p^a/2) → E),
      (w).IsEquiv v ∧ -WithZero.log (v (p : E)) = 1 ∧
      Function.Injective r ∧
      (∀ t : E, (Module31.cuspPolynomial (p^a) s (f d)).eval t = 0 ↔
        ∃ l, r l = t) ∧
      ∀ i : Fin (p^a/2),
        -WithZero.log (v (r (some (i,true))-r (some (i,false)))) =
          (k-2*(a : ℚ)+2*(-WithZero.log (v (1-(f z)^(i.val+1)))))/2 ∧
        B < -WithZero.log (v (r (some (i,true))-r (some (i,false)))) := by
  letI : (q).asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
    Module32.primeAbove_liesOver L p
  have hsmall : w (p : E) < 1 := by
    simpa only [Int.cast_natCast] using
      (Module32.completion_int_lt_one L p q (p : ℤ)).2 (dvd_refl _)
  have hp0 : (p : E) ≠ 0 :=
    fun h => by
      have hz0 : (p : K) = 0 := (f).injective (by simpa only [map_natCast,map_zero] using h)
      exact (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero) hz0
  obtain ⟨v,hv,hn,_⟩ := exists_normalized_rational_valuation w (p : E) hp0 hsmall
  have heq : (w).IsEquiv (v.comap (RingHom.id E)) := by
    simpa only [Valuation.comap_id] using hv
  have hn' : -WithZero.log (v ((RingHom.id E) (p : E))) = 1 := hn
  obtain ⟨r,hi,hr,_,hpair,_⟩ :=
    signed_terminal_root_audit p a s z x (RingHom.id E) v heq hn' hz ho hx hcase
  refine ⟨v,r,hv,hn,hi,?_,?_⟩
  · simpa only [Polynomial.map_id] using hr
  · simpa only [RingHom.id_apply] using hpair

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.terminal_twins_in_actual_completion


/-! Prescribed p-adic closure valuation: the embedding is constructed
over Q_p, and its compatibility is deduced from spectral norm
uniqueness and the actual completion's canonical base valuation. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
open PaperIIClean.Manuscript.CuspValuationTransport
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (signedPerturbation (K := K) s x)
local notation "L" => (Module32.ScaleField (p^a) s z d)
local notation "q" => (Module32.primeAbove L p)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local notation "T" => (AlgebraicClosure ℚ_[p])
local notation "ord" => (fun (v : Valuation T ℚᵐ⁰) (t : T) => -WithZero.log (v t))
local notation "k" => (padicValRat p x : ℚ)
local notation "B" => (2/((p : ℚ)-1))
local notation "Q" => (Module31.cuspPolynomial (p^a) s (f d))

theorem prescribed_closure_embedding_compatible
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap ℚ_[p] T)))
    (hn : ord u (p : T) = 1) :
    ∃ g : E →+* T, (w).IsEquiv (u.comap g) ∧
      ord u (g (p : E)) = 1 := by
  let pp : Nat.Primes := ⟨p,Fact.out⟩
  letI : (q).asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
    Module32.primeAbove_liesOver L p
  let j := Module38.padicEmbedding q pp
  letI : Algebra ℚ_[p] E := j.toAlgebra
  letI : Module.Finite ℚ_[p] E := Module38.padicEmbedding_finite q pp
  letI : Algebra.IsAlgebraic ℚ_[p] E := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨g,_,hg⟩ := Module38.completion_ring_embedding_in_padic_closure q pp
  have hsmall : w (p : E) < 1 := by
    simpa only [Int.cast_natCast] using
      (Module32.completion_int_lt_one L p q (p : ℤ)).2 (dvd_refl _)
  have hp0 : (p : E) ≠ 0 := by
    intro hp
    have hpk : (p : K) = 0 := (f).injective (by simpa only [map_natCast,map_zero] using hp)
    exact (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero) hpk
  obtain ⟨v,hv,hnv,_⟩ := exists_normalized_rational_valuation w (p : E) hp0 hsmall
  have hvbase : (Padic.mulValuation (p := p)).IsEquiv
      (v.comap (algebraMap ℚ_[p] E)) :=
    (Module38.padicEmbedding_preserves_valuation_equiv q pp).trans
      (hv.comap j)
  have hubase : (Padic.mulValuation (p := p)).IsEquiv
      ((u.comap g).comap (algebraMap ℚ_[p] E)) := by
    intro y y'
    change Padic.mulValuation y ≤ Padic.mulValuation y' ↔
      u (g (j y)) ≤ u (g (j y'))
    rw [hg y,hg y']
    exact hbase y y'
  have hnu : -WithZero.log ((u.comap g) (p : E)) = 1 := by
    change -WithZero.log (u (g (p : E))) = 1
    rw [map_natCast]
    exact hn
  have he := normalized_padic_valuation_unique v (u.comap g) hvbase hubase hnv hnu
  exact ⟨g,hv.trans (Valuation.IsEquiv.of_eq he),hnu⟩

/-- Identify the transported polynomial with the manuscript's signed
Dickson polynomial, without changing the perturbation parameter. -/
theorem mapped_cusp_polynomial_eq (g : E →+* T) :
    (Q).map g = Module31.cuspPolynomial (p^a) s
      (if s then -(4*(x : T)) else 4*(x : T)) := by
  letI : CharZero E := by
    constructor
    intro m n h
    apply (Nat.cast_injective (R := K))
    apply (f).injective
    simpa only [map_natCast] using h
  have hD : (Module26.D E (p^a)).map g = Module26.D T (p^a) := by
    unfold Module26.D
    rw [Polynomial.map_map, RingHom.ext_int (g.comp (Int.castRingHom E)) (Int.castRingHom T)]
  have hd : g (f d) = (if s then -(4*(x : T)) else 4*(x : T)) := by
    change (g.comp (f)) d = _
    cases s <;> simp only [signedPerturbation, Bool.false_eq_true, if_false, if_true,
      map_neg, map_mul, map_ofNat, map_ratCast]
  unfold Module31.cuspPolynomial Module31.cuspBase
  rw [Polynomial.map_sub,Polynomial.map_sub,hD,Polynomial.map_C,Polynomial.map_C,
    Module31.endpoint_map,hd]

/-- Simultaneous root certificate for both cusp bounds in the actual
p-adic algebraic closure and its prescribed normalized valuation. -/
theorem terminal_roots_prescribed_closure
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap ℚ_[p] T)))
    (hn : ord u (p : T) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (hcase : (5 ≤ p ∧ 2*(a : ℚ)+1 ≤ k) ∨
      (p = 3 ∧ 2 ≤ a ∧ 2*(a : ℚ)+2 ≤ k)) :
    ∃ (zeta : T) (r : Module31.RootLabel (p^a/2) → T),
      IsPrimitiveRoot zeta (p^a) ∧ Function.Injective r ∧
      (∀ t : T, (Module31.cuspPolynomial (p^a) s
        (if s then -(4*(x : T)) else 4*(x : T))).eval t = 0 ↔ ∃ l, r l = t) ∧
      (∀ i : Fin (p^a/2), ∀ b : Bool,
        ord u (r (some (i,b))-Module31.centre s zeta i.val) =
          (k-2*(a : ℚ)+2*ord u (1-zeta^(i.val+1)))/2 ∧
        B < ord u (r (some (i,b))-Module31.centre s zeta i.val)) ∧
      (∀ i : Fin (p^a/2),
        ord u (r (some (i,true))-r (some (i,false))) =
          (k-2*(a : ℚ)+2*ord u (1-zeta^(i.val+1)))/2 ∧
        B < ord u (r (some (i,true))-r (some (i,false)))) ∧
      ord u (r none-Module31.endpoint T s) = k-2*(a : ℚ) ∧
      1 ≤ ord u (r none-Module31.endpoint T s) ∧
      B < ord u (r none-Module31.endpoint T s) ∧
      (p = 3 → 2 ≤ ord u (r none-Module31.endpoint T s)) ∧
      (∀ i : Fin (p^a/2), ∀ t : T, (Module31.cuspPolynomial (p^a) s
        (if s then -(4*(x : T)) else 4*(x : T))).eval t = 0 →
        (u (t-Module31.centre s zeta i.val) ≤
          u (r (some (i,true))-Module31.centre s zeta i.val) ↔
          t = r (some (i,true)) ∨ t = r (some (i,false)))) ∧
      (∀ l l' : Module31.RootLabel (p^a/2), Module31.rootBlock l ≠ Module31.rootBlock l' →
        ord u (r l-r l') ≤ B) ∧
      (∀ l : Module31.RootLabel (p^a/2), r l ≠ (2 : T)) ∧
      (s = false → ∀ l : Module31.RootLabel (p^a/2), ord u (r l-2) = 0) ∧
      (s = true → ord u (r none-2) = k-2*(a : ℚ) ∧
        ∀ i : Fin (p^a/2), ∀ b : Bool,
          ord u (r (some (i,b))-2) = 2*ord u (1-zeta^(i.val+1)) ∧
          ord u (r (some (i,b))-2) ≤ B) := by
  obtain ⟨g,hg,hn'⟩ := prescribed_closure_embedding_compatible p a s z x u hbase hn
  obtain ⟨r,hi,hr⟩ := signed_terminal_root_audit p a s z x g u hg hn' hz ho hx hcase
  rw [mapped_cusp_polynomial_eq p a s z x g] at hr
  exact ⟨g (f z),r,(hz.map_of_injective (f).injective).map_of_injective g.injective,hi,hr⟩

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.prescribed_closure_embedding_compatible
#print axioms PaperIIClean.Module42.terminal_roots_prescribed_closure


/-! DDMM arithmetic in the prescribed normalized closure, rather than
merely in an existentially chosen extension valuation. The root set
is the full branch polynomial, including the fixed point 2. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
open PaperIIClean.Manuscript.CuspValuationTransport
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (signedPerturbation (K := K) s x)
local notation "L" => (Module32.ScaleField (p^a) s z d)
local notation "q" => (Module32.primeAbove L p)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local notation "T" => (AlgebraicClosure ℚ_[p])
local notation "P" => (manuscriptBranch T (p^a) (cuspParameter s x))
local instance : CharZero E := by
  constructor
  intro m n h
  apply (Nat.cast_injective (R := K))
  apply (f).injective
  simpa only [map_natCast] using h

theorem ddmm_prescribed_cusp_arithmetic
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap ℚ_[p] T)))
    (hn : -WithZero.log (u (p : T)) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (hN : 5 ≤ p^a)
    (hk : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ)) :
    (P).Monic ∧ (P).Separable ∧ (P).natDegree = p^a+1 ∧
    ∃ R : Finset T,
      (∀ y : T, (P).eval y = 0 ↔ y ∈ R) ∧ R.card = p^a+1 ∧
      (∀ C : Finset T, Module34.IsCluster u R C →
        ((Module41.allChildren u R C).filter (fun S => S.card % 2 = 1)).card ≤ 2) ∧
      ∃ genus : ℕ, 2 ≤ genus ∧ (P).natDegree = 2*genus+2 := by
  classical
  obtain ⟨hm,hsep,hdeg,_,_,_,_,_,_,_,hgen⟩ :=
    manuscript_branch_ddmm_data p a s z x hz ho hx hN hk
  obtain ⟨g,hgu,_⟩ := prescribed_closure_embedding_compatible p a s z x u hbase hn
  obtain ⟨F⟩ := Module32.completed_cusp_family p a s z x hz ho hx hk
  have hz' : IsPrimitiveRoot (f z) (p^a) := hz.map_of_injective (f).injective
  have hpv := Module32.scale_completion_prime_log (p^a) s z d p
  have hs : Function.Surjective w := Module39.completion_valuation_surjective q
  have h2 := (Module35.fixed_root_data w p a s (f z) (f d) F hz' ho hpv).1
  have hp := Module36.full_branch_pairing w p a s (f z) (f d) F hz' ho hpv
  let R₀ := Module35.branchRoots w p a s (f z) (f d) F
  let e := Module39.valueTransport w g u hs
  have he : StrictMono e := Module39.valueTransport_strictMono w g u hs hgu
  have hval : ∀ y : E, u (g y) = e (w y) :=
    fun y => (Module39.valueTransport_spec w g u hs hgu y).symm
  refine ⟨hm,hsep,hdeg,Finset.image g R₀,?_,?_,?_,hgen⟩
  · intro y
    rw [← completedBranch_map_to_manuscript p a s z x g,
      ← completed_signed_identity p a s z x]
    rw [Module35.full_branch_extension_exhaustion w p a s (f z) (f d) F g ho.pow h2,
      Finset.mem_image]
  · rw [Finset.card_image_of_injective _ g.injective]
    exact Module35.full_branch_card w p a s (f z) (f d) F ho.pow h2
  · intro C hC
    exact Module37.image_odd_children g w u R₀
      (Module36.branchPartner w p a s (f z) (f d) F) e he hval
      (Module36.thresholdRadius w p (2/((p : ℚ)-1))) hp.1 hp.2 hC _
      (fun S hS => (Module41.mem_allChildren u).mp hS)

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.ddmm_prescribed_cusp_arithmetic


/-! Relabel the full root family for any primitive generator fixed in advance. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
open PaperIIClean.Manuscript.CuspValuationTransport
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "d" => (signedPerturbation (K := K) s x)
local notation "L" => (Module32.ScaleField (p^a) s z d)
local notation "q" => (Module32.primeAbove L p)
local notation "E" => (Module32.ScaleCompletion (p^a) s z d p)
local notation "f" => (Module32.scaleEmbedding (p^a) s z d p)
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)
local notation "T" => (AlgebraicClosure ℚ_[p])
local notation "ord" => (fun (v : Valuation T ℚᵐ⁰) (t : T) => -WithZero.log (v t))
local notation "k" => (padicValRat p x : ℚ)
local notation "B" => (2/((p : ℚ)-1))
local notation "Q" => (Module31.cuspPolynomial (p^a) s (f d))

theorem terminal_roots_fixed_generator
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap ℚ_[p] T)))
    (hn : ord u (p : T) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (zeta : T) (hzet : IsPrimitiveRoot zeta (p^a))
    (hcase : (5 ≤ p ∧ 2*(a : ℚ)+1 ≤ k) ∨
      (p = 3 ∧ 2 ≤ a ∧ 2*(a : ℚ)+2 ≤ k)) :
    ∃ r : Module31.RootLabel (p^a/2) → T,
      Function.Injective r ∧
      (∀ t : T, (Module31.cuspPolynomial (p^a) s
        (if s then -(4*(x : T)) else 4*(x : T))).eval t = 0 ↔ ∃ l, r l = t) ∧
      (∀ i : Fin (p^a/2), ∀ b : Bool,
        ord u (r (some (i,b))-Module31.centre s zeta i.val) =
          (k-2*(a : ℚ)+2*ord u (1-zeta^(i.val+1)))/2 ∧
        B < ord u (r (some (i,b))-Module31.centre s zeta i.val)) ∧
      (∀ i : Fin (p^a/2),
        ord u (r (some (i,true))-r (some (i,false))) =
          (k-2*(a : ℚ)+2*ord u (1-zeta^(i.val+1)))/2 ∧
        B < ord u (r (some (i,true))-r (some (i,false)))) ∧
      ord u (r none-Module31.endpoint T s) = k-2*(a : ℚ) ∧
      1 ≤ ord u (r none-Module31.endpoint T s) ∧
      B < ord u (r none-Module31.endpoint T s) ∧
      (p = 3 → 2 ≤ ord u (r none-Module31.endpoint T s)) ∧
      (∀ i : Fin (p^a/2), ∀ t : T, (Module31.cuspPolynomial (p^a) s
        (if s then -(4*(x : T)) else 4*(x : T))).eval t = 0 →
        (u (t-Module31.centre s zeta i.val) ≤
          u (r (some (i,true))-Module31.centre s zeta i.val) ↔
          t = r (some (i,true)) ∨ t = r (some (i,false)))) ∧
      (∀ l l' : Module31.RootLabel (p^a/2), Module31.rootBlock l ≠ Module31.rootBlock l' →
        ord u (r l-r l') ≤ B) ∧
      (∀ l : Module31.RootLabel (p^a/2), r l ≠ (2 : T)) ∧
      (s = false → ∀ l : Module31.RootLabel (p^a/2), ord u (r l-2) = 0) ∧
      (s = true → ord u (r none-2) = k-2*(a : ℚ) ∧
        ∀ i : Fin (p^a/2), ∀ b : Bool,
          ord u (r (some (i,b))-2) = 2*ord u (1-zeta^(i.val+1)) ∧
          ord u (r (some (i,b))-2) ≤ B) := by
  classical
  obtain ⟨zz,r,hzz,hi,hr,ht,hpair,hs,h1,hB,h3,hdisc,hcross,hne,hneg,hpos⟩ :=
    terminal_roots_prescribed_closure p a s z x u hbase hn hz ho hx hcase
  obtain ⟨e,he⟩ := Module31.centres_reindex hzet hzz ho.pow s
  let ec : Module31.RootLabel (p^a/2) ≃ Module31.RootLabel (p^a/2) :=
    Equiv.optionCongr (Equiv.prodCongr e (Equiv.refl Bool))
  let rr : Module31.RootLabel (p^a/2) → T := r ∘ ec
  have hrnone : rr none = r none := rfl
  have hrsome (i : Fin (p^a/2)) (b : Bool) : rr (some (i,b)) = r (some (e i,b)) := rfl
  have hpv : WithZero.log (u (p : T)) ≠ 0 := by
    intro h
    change -WithZero.log (u (p : T)) = 1 at hn
    rw [h,neg_zero] at hn
    norm_num at hn
  have hoff (v : T) (hv : IsPrimitiveRoot v (p^a)) (i : Fin (p^a/2)) :
      ord u (Module31.centre s v i.val - Module31.endpoint T s) =
        2*ord u (1-v^(i.val+1)) := by
    obtain ⟨hj,hh⟩ := Module28.half_index (ho.pow : Odd (p^a)) (Finset.mem_range.mpr i.isLt)
    have h := (PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation.center_bounds u p a hv hpv).1
      (i.val+1) hj hh
    simp only [PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation.vnorm_eq_additive u p _ hn] at h
    cases s
    · simpa [Module31.centre,Module31.endpoint,sub_neg_eq_add] using h.1
    · simpa [Module31.centre,Module31.endpoint] using h.2.1
  have hdep (i : Fin (p^a/2)) :
      2*ord u (1-zeta^(i.val+1)) = 2*ord u (1-zz^((e i).val+1)) := by
    rw [← hoff zeta hzet i, ← hoff zz hzz (e i), he i]
  refine ⟨rr,hi.comp ec.injective,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    constructor
    · intro h
      obtain ⟨l,hl⟩ := (hr t).mp h
      obtain ⟨l',rfl⟩ := ec.surjective l
      exact ⟨l',hl⟩
    · rintro ⟨l,hl⟩
      exact (hr t).mpr ⟨ec l,hl⟩
  · intro i b
    rw [hrsome,he i,hdep i]
    exact ht (e i) b
  · intro i
    rw [hrsome,hrsome,hdep i]
    exact hpair (e i)
  · simpa only [hrnone] using hs
  · simpa only [hrnone] using h1
  · simpa only [hrnone] using hB
  · simpa only [hrnone] using h3
  · intro i t h
    rw [hrsome,hrsome,he i]
    exact hdisc (e i) t h
  · intro l l' hl
    have hblock (l : Module31.RootLabel (p^a/2)) :
        Module31.rootBlock (ec l) = e.optionCongr (Module31.rootBlock l) := by
      cases l with
      | none => rfl
      | some v => obtain ⟨i,b⟩ := v; rfl
    apply hcross (ec l) (ec l')
    intro h
    apply hl
    apply e.optionCongr.injective
    simpa only [hblock] using h
  · intro l
    exact hne (ec l)
  · intro h l
    exact hneg h (ec l)
  · intro h
    obtain ⟨h0,htw⟩ := hpos h
    refine ⟨?_,?_⟩
    · simpa only [hrnone] using h0
    · intro i b
      rw [hrsome,hdep i]
      exact htw (e i) b

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.terminal_roots_fixed_generator


/-! Manuscript #28/#32: use the same prescribed generator and the same
root labels for the actual full branch equation.  At the positive cusp
the extra branch point is the partner of the endpoint root, rather than
an additional singleton. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)
local notation "T" => (AlgebraicClosure ℚ_[p])
local notation "ord" => (fun (v : Valuation T ℚᵐ⁰) (t : T) => -WithZero.log (v t))
local notation "k" => (padicValRat p x : ℚ)
local notation "B" => (2/((p : ℚ)-1))
local notation "Q" => (Module31.cuspPolynomial (p^a) s (signedPerturbation (K := T) s x))
local notation "P" => (manuscriptBranch T (p^a) (cuspParameter s x))

theorem fixed_generator_full_branch
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap ℚ_[p] T)))
    (hn : ord u (p : T) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (zeta : T) (hzet : IsPrimitiveRoot zeta (p^a))
    (hcase : (5 ≤ p ∧ 2*(a : ℚ)+1 ≤ k) ∨
      (p = 3 ∧ 2 ≤ a ∧ 2*(a : ℚ)+2 ≤ k)) :
    ∃ r : Module31.RootLabel (p^a/2) → T,
      Function.Injective r ∧
      (∀ t : T, (P).eval t = 0 ↔ t = 2 ∨ ∃ l, r l = t) ∧
      (∀ l, r l ≠ (2 : T)) ∧
      (∀ i : Fin (p^a/2), ∀ b : Bool,
        ord u (r (some (i,b))-Module31.centre s zeta i.val) =
          (k-2*(a : ℚ)+2*ord u (1-zeta^(i.val+1)))/2 ∧
        B < ord u (r (some (i,b))-Module31.centre s zeta i.val)) ∧
      (∀ i : Fin (p^a/2),
        ord u (r (some (i,true))-r (some (i,false))) =
          (k-2*(a : ℚ)+2*ord u (1-zeta^(i.val+1)))/2 ∧
        B < ord u (r (some (i,true))-r (some (i,false)))) ∧
      ord u (r none-Module31.endpoint T s) = k-2*(a : ℚ) ∧
      1 ≤ ord u (r none-Module31.endpoint T s) ∧
      (p = 3 → 2 ≤ ord u (r none-Module31.endpoint T s)) ∧
      (∀ i : Fin (p^a/2), ∀ t : T, (Q).eval t = 0 →
        (u (t-Module31.centre s zeta i.val) ≤
          u (r (some (i,true))-Module31.centre s zeta i.val) ↔
          t = r (some (i,true)) ∨ t = r (some (i,false)))) ∧
      (∀ l l' : Module31.RootLabel (p^a/2), Module31.rootBlock l ≠ Module31.rootBlock l' →
        ord u (r l-r l') ≤ B) ∧
      (s = false → ∀ l : Module31.RootLabel (p^a/2), ord u (r l-2) = 0) ∧
      (s = true → ord u (r none-2) = k-2*(a : ℚ) ∧
        B < ord u (r none-2) ∧
        ∀ i : Fin (p^a/2), ∀ b : Bool,
          ord u (r (some (i,b))-2) = 2*ord u (1-zeta^(i.val+1)) ∧
          ord u (r (some (i,b))-2) ≤ B) := by
  obtain ⟨r,hi,hr,ht,hpair,hs,h1,hB,h3,hdisc,hcross,hne,hneg,hpos⟩ :=
    terminal_roots_fixed_generator p a s z x u hbase hn hz ho hx zeta hzet hcase
  have hpoly : P = (X-C 2)*Q := by
    cases s
    · simp [manuscriptBranch,cuspParameter,signedPerturbation,Module31.cuspPolynomial,Module31.cuspBase,Module31.endpoint]
    · change manuscriptBranch T (p^a) (1-x) =
        Module35.fullBranchPolynomial p a true (-(4*(x : T)))
      have hcast : ((1-x : ℚ) : T) = 1-(x : T) := by push_cast; ring
      unfold manuscriptBranch
      rw [hcast]
      have h := Module35.signed_branch_identity p a true (1-(x : T))
      rw [sub_sub_cancel] at h
      exact h.symm
  refine ⟨r,hi,?_,hne,ht,hpair,hs,h1,h3,hdisc,hcross,hneg,?_⟩
  · intro t
    rw [hpoly,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,mul_eq_zero,sub_eq_zero]
    change (t = 2 ∨ (Module31.cuspPolynomial (p^a) s
      (if s then -(4*(x : T)) else 4*(x : T))).eval t = 0) ↔ _
    rw [hr]
  · intro h
    obtain ⟨h0,htw⟩ := hpos h
    refine ⟨h0,?_,htw⟩
    simpa [h,Module31.endpoint] using hB

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.fixed_generator_full_branch


/-! Both manuscript depth alternatives give the DDMM branch hypotheses
on one prescribed normalized valuation, without changing the valuation
or the polynomial when changing cusps. This is the arithmetic input
to #30/#33, not an assertion about Jacobian reduction. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (z : K) (xi : ℚ)
local notation "T" => (AlgebraicClosure ℚ_[p])
local notation "P" => (manuscriptBranch T (p^a) xi)

theorem ddmm_two_cusp_prescribed_arithmetic
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap ℚ_[p] T)))
    (hn : -WithZero.log (u (p : T)) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    (hxi : xi ≠ 0) (hxi1 : xi ≠ 1) (hN : 5 ≤ p^a)
    (hcase : (5 ≤ p ∧
      (2*(a : ℚ)+1 ≤ (padicValRat p xi : ℚ) ∨
       2*(a : ℚ)+1 ≤ (padicValRat p (1-xi) : ℚ))) ∨
      (p = 3 ∧ 2 ≤ a ∧
      (2*(a : ℚ)+2 ≤ (padicValRat p xi : ℚ) ∨
       2*(a : ℚ)+2 ≤ (padicValRat p (1-xi) : ℚ)))) :
    (P).Monic ∧ (P).Separable ∧ (P).natDegree = p^a+1 ∧
    ∃ R : Finset T,
      (∀ y : T, (P).eval y = 0 ↔ y ∈ R) ∧ R.card = p^a+1 ∧
      (∀ C : Finset T, Module34.IsCluster u R C →
        ((Module41.allChildren u R C).filter (fun S => S.card % 2 = 1)).card ≤ 2) ∧
      ∃ genus : ℕ, 2 ≤ genus ∧ (P).natDegree = 2*genus+2 := by
  have hdepth : ∀ x : ℚ,
      ((5 ≤ p ∧ 2*(a : ℚ)+1 ≤ (padicValRat p x : ℚ)) ∨
        (p = 3 ∧ 2*(a : ℚ)+2 ≤ (padicValRat p x : ℚ))) →
      2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ) := by
    intro x h
    rcases h with ⟨hp,hk⟩ | ⟨hp,hk⟩
    · exact Module31.deep_general (p := p) a _ hp hk
    · subst p
      exact Module31.deep_ternary a _ hk
  have hdisj :
      2*(2/((p : ℚ)-1)) ≤ (padicValRat p xi : ℚ)-2*(a : ℚ) ∨
      2*(2/((p : ℚ)-1)) ≤ (padicValRat p (1-xi) : ℚ)-2*(a : ℚ) := by
    rcases hcase with ⟨hp,h | h⟩ | ⟨hp,_,h | h⟩
    · exact Or.inl (hdepth xi (Or.inl ⟨hp,h⟩))
    · exact Or.inr (hdepth (1-xi) (Or.inl ⟨hp,h⟩))
    · exact Or.inl (hdepth xi (Or.inr ⟨hp,h⟩))
    · exact Or.inr (hdepth (1-xi) (Or.inr ⟨hp,h⟩))
  rcases hdisj with hk | hk
  · simpa [cuspParameter] using
      ddmm_prescribed_cusp_arithmetic p a false z xi u hbase hn hz ho hxi hN hk
  · have hx : 1-xi ≠ 0 := sub_ne_zero.mpr (Ne.symm hxi1)
    have hparam : cuspParameter true (1-xi) = xi := by
      simp [cuspParameter]
    simpa only [hparam] using
      ddmm_prescribed_cusp_arithmetic p a true z (1-xi) u hbase hn hz ho hx hN hk

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.ddmm_two_cusp_prescribed_arithmetic


/-! Geometric starting point for the DDMM application: construct the
actual affine coordinate ring of W^2=P(Z), not a model consisting
only of genus and toric-rank integers.  The projective normalization,
geometric genus and Jacobian reduction remain separate. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable (L : Type*) [Field L]

def branchEquation (N : ℕ) (xi : ℚ) : Polynomial (Polynomial L) :=
  X^2 - C (Module42.manuscriptBranch L N xi)

theorem branchEquation_monic (N : ℕ) (xi : ℚ) :
    (branchEquation L N xi).Monic := by
  unfold branchEquation
  exact Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)

theorem branchEquation_degree (N : ℕ) (xi : ℚ) :
    (branchEquation L N xi).natDegree = 2 := by
  unfold branchEquation
  compute_degree!

abbrev affineCoordinateRing (N : ℕ) (xi : ℚ) :=
  AdjoinRoot (branchEquation L N xi)

def affineDoubleCoverBasis (N : ℕ) (xi : ℚ) :
    Module.Basis (Fin 2) (Polynomial L) (affineCoordinateRing L N xi) :=
  (AdjoinRoot.powerBasisAux' (branchEquation_monic L N xi)).reindex
    (finCongr (branchEquation_degree L N xi))

theorem affine_branch_relation (N : ℕ) (xi : ℚ) :
    (AdjoinRoot.root (branchEquation L N xi))^2 =
      algebraMap (Polynomial L) (affineCoordinateRing L N xi)
        (Module42.manuscriptBranch L N xi) := by
  have h := AdjoinRoot.eval₂_root (branchEquation L N xi)
  unfold branchEquation at h
  simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.affineDoubleCoverBasis
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_branch_relation


/-! The two affine charts of the hyperelliptic model: the branch
polynomial is separable, so the affine Jacobian criterion has no
singular point. The reversed polynomial gives the infinity chart,
and monicity gives precisely its two distinct unramified points at
infinity. The scheme gluing, geometric genus and Jacobian reduction
are not asserted here. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable {L : Type*} [Field L] [CharZero L]

theorem affine_gradient_nonzero (N : ℕ) (xi : ℚ)
    (hsep : (Module42.manuscriptBranch L N xi).Separable)
    (z w : L) (h : w^2 = (Module42.manuscriptBranch L N xi).eval z) :
    (2 : L)*w ≠ 0 ∨ (derivative (Module42.manuscriptBranch L N xi)).eval z ≠ 0 := by
  by_cases hw : w = 0
  · right
    have hz : (Module42.manuscriptBranch L N xi).eval z = 0 := by
      simpa [hw] using h.symm
    apply hsep.eval₂_derivative_ne_zero (RingHom.id L)
    simpa using hz
  · exact Or.inl (mul_ne_zero (by norm_num) hw)

def infinityBranch (N : ℕ) (xi : ℚ) : Polynomial L :=
  (Module42.manuscriptBranch L N xi).reverse

theorem infinity_branch_at_zero (N : ℕ) (xi : ℚ)
    (hm : (Module42.manuscriptBranch L N xi).Monic) :
    (infinityBranch (L := L) N xi).eval 0 = 1 := by
  change (Module42.manuscriptBranch L N xi).reverse.eval 0 = 1
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse]
  exact hm

theorem infinity_points (N : ℕ) (xi : ℚ)
    (hm : (Module42.manuscriptBranch L N xi).Monic) :
    (∀ w : L, w^2 = (infinityBranch (L := L) N xi).eval 0 ↔ w = 1 ∨ w = -1) ∧
      (1 : L) ≠ -1 ∧
      (∀ w : L, w^2 = (infinityBranch (L := L) N xi).eval 0 → (2 : L)*w ≠ 0) := by
  have he := infinity_branch_at_zero N xi hm
  refine ⟨?_,by norm_num,?_⟩
  · intro w
    rw [he]
    constructor
    · intro hw
      have hz : (w-1)*(w+1)=0 := by linear_combination hw
      rcases mul_eq_zero.mp hz with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    · rintro (rfl | rfl) <;> norm_num
  · intro w hw
    apply mul_ne_zero (by norm_num)
    intro h0
    rw [h0,he] at hw
    norm_num at hw

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_gradient_nonzero
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_points


/-! The actual coordinate transition between the two affine charts
of the even-degree double cover. This verifies the equation on the
overlap before attempting the scheme gluing. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable {L : Type*} [Field L]

theorem infinity_chart_transition (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (z w : L) (hz : z ≠ 0)
    (hw : w^2 = (Module42.manuscriptBranch L N xi).eval z) :
    (w*(z⁻¹)^(g+1))^2 = (infinityBranch (L := L) N xi).eval z⁻¹ := by
  let f := Module42.manuscriptBranch L N xi
  letI : Invertible z := invertibleOfNonzero hz
  have hrev : f.reverse.eval z⁻¹ * z^f.natDegree = f.eval z := by
    simpa [invOf_eq_inv] using Polynomial.eval₂_reverse_mul_pow (RingHom.id L) z f
  change (w*(z⁻¹)^(g+1))^2 = f.reverse.eval z⁻¹
  apply mul_right_cancel₀ (pow_ne_zero (2*g+2) hz)
  have he : (g+1)*2 = 2*g+2 := by omega
  calc
    (w*(z⁻¹)^(g+1))^2*z^(2*g+2) =
        w^2*((z⁻¹)^(2*g+2)*z^(2*g+2)) := by
          rw [mul_pow,← pow_mul,he,mul_assoc]
    _ = w^2 := by rw [← mul_pow,inv_mul_cancel₀ hz,one_pow,mul_one]
    _ = f.eval z := hw
    _ = f.reverse.eval z⁻¹*z^(2*g+2) := by rw [← hd,hrev]

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_chart_transition


/-! Finite rank-two coordinate algebra and inverse chart transition.
These are the algebraic prerequisites for gluing the double cover
over the two affine lines of the projective line. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable {L : Type*} [Field L]

theorem affine_double_cover_finite (N : ℕ) (xi : ℚ) :
    Module.Finite (Polynomial L) (affineCoordinateRing L N xi) :=
  Module.Finite.of_basis (affineDoubleCoverBasis L N xi)

theorem chart_transition_inverse (g : ℕ) (z w : L) (hz : z ≠ 0) :
    (z⁻¹)⁻¹ = z ∧ (w*(z⁻¹)^(g+1))*((z⁻¹)⁻¹)^(g+1) = w := by
  constructor
  · exact inv_inv z
  · rw [inv_inv,mul_assoc,← mul_pow,inv_mul_cancel₀ hz,one_pow,mul_one]

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_double_cover_finite
#print axioms PaperIIClean.Manuscript.ToricGeometry.chart_transition_inverse


/-! Promote the finite coordinate algebras to actual finite morphisms
of affine schemes on both charts. This is the local geometric
finiteness assertion required for the projective double cover. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable (L : Type*) [Field L]

def infinityEquation (N : ℕ) (xi : ℚ) : Polynomial (Polynomial L) :=
  X^2 - C (infinityBranch (L := L) N xi)

abbrev infinityCoordinateRing (N : ℕ) (xi : ℚ) :=
  AdjoinRoot (infinityEquation L N xi)

theorem infinityEquation_monic (N : ℕ) (xi : ℚ) :
    (infinityEquation L N xi).Monic :=
  Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)

theorem infinityEquation_degree (N : ℕ) (xi : ℚ) :
    (infinityEquation L N xi).natDegree = 2 := by
  unfold infinityEquation
  compute_degree!

def infinityDoubleCoverBasis (N : ℕ) (xi : ℚ) :
    Module.Basis (Fin 2) (Polynomial L) (infinityCoordinateRing L N xi) :=
  (AdjoinRoot.powerBasisAux' (infinityEquation_monic L N xi)).reindex
    (finCongr (infinityEquation_degree L N xi))

def affineCoverMap (N : ℕ) (xi : ℚ) :
    Spec (CommRingCat.of (affineCoordinateRing L N xi)) ⟶
      Spec (CommRingCat.of (Polynomial L)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial L) (affineCoordinateRing L N xi)))

def infinityCoverMap (N : ℕ) (xi : ℚ) :
    Spec (CommRingCat.of (infinityCoordinateRing L N xi)) ⟶
      Spec (CommRingCat.of (Polynomial L)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial L) (infinityCoordinateRing L N xi)))

theorem affine_cover_map_finite (N : ℕ) (xi : ℚ) :
    IsFinite (affineCoverMap L N xi) := by
  unfold affineCoverMap
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr (affine_double_cover_finite N xi)

theorem infinity_cover_map_finite (N : ℕ) (xi : ℚ) :
    IsFinite (infinityCoverMap L N xi) := by
  unfold infinityCoverMap
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr (Module.Finite.of_basis (infinityDoubleCoverBasis L N xi))

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_cover_map_finite
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_cover_map_finite


/-! Transition on arbitrary commutative test rings, rather than
only on field-valued points. This is the universal-property input
for constructing the overlap morphisms of the two affine schemes. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable {L S : Type*} [Field L] [CommRing S]

theorem reverse_equation_on_unit_overlap
    (i : L →+* S) (f : Polynomial L) (g : ℕ)
    (hd : f.natDegree = 2*g+2)
    (z : Sˣ) (w : S) (hw : w^2 = f.eval₂ i (z : S)) :
    (w*(↑z⁻¹ : S)^(g+1))^2 = f.reverse.eval₂ i (↑z⁻¹ : S) := by
  letI : Invertible (z : S) := z.invertible
  have hrev := Polynomial.eval₂_reverse_mul_pow i (z : S) f
  rw [invOf_units,hd] at hrev
  have he : (g+1)*2 = 2*g+2 := by omega
  calc
    (w*(↑z⁻¹ : S)^(g+1))^2 =
        w^2*(↑z⁻¹ : S)^(2*g+2) := by rw [mul_pow,← pow_mul,he]
    _ = f.reverse.eval₂ i (↑z⁻¹ : S) *
        ((z : S)^(2*g+2)*(↑z⁻¹ : S)^(2*g+2)) := by rw [hw,← hrev,mul_assoc]
    _ = f.reverse.eval₂ i (↑z⁻¹ : S) := by rw [← mul_pow,z.mul_inv,one_pow,mul_one]

/-- The transition satisfies the defining equation of the infinity
coordinate algebra, so produces an actual homomorphism to every
test ring in which the original base coordinate is invertible. -/
def infinity_overlap_hom (i : L →+* S) (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (z : Sˣ) (w : S)
    (hw : w^2 = (Module42.manuscriptBranch L N xi).eval₂ i (z : S)) :
    infinityCoordinateRing L N xi →+* S :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom i (↑z⁻¹ : S))
    (w*(↑z⁻¹ : S)^(g+1)) (by
      unfold infinityEquation infinityBranch
      simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
        Polynomial.eval₂_C,Polynomial.coe_eval₂RingHom]
      exact sub_eq_zero.mpr (reverse_equation_on_unit_overlap i _ g hd z w hw))

theorem infinity_overlap_hom_coordinates (i : L →+* S) (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (z : Sˣ) (w : S)
    (hw : w^2 = (Module42.manuscriptBranch L N xi).eval₂ i (z : S)) :
    infinity_overlap_hom i N g xi hd z w hw
      (AdjoinRoot.root (infinityEquation L N xi)) = w*(↑z⁻¹ : S)^(g+1) ∧
    infinity_overlap_hom i N g xi hd z w hw
      (AdjoinRoot.of (infinityEquation L N xi) X) = (↑z⁻¹ : S) := by
  constructor
  · simp [infinity_overlap_hom]
  · simp [infinity_overlap_hom]

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.reverse_equation_on_unit_overlap
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_overlap_hom_coordinates


/-! Apply the test-ring transition to the actual localization of
the affine coordinate algebra at Z. The resulting morphism is from
the infinity chart to the overlap ring; the inverted infinity
coordinate is a unit there. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable (L : Type*) [Field L]

def affineBaseCoordinate (N : ℕ) (xi : ℚ) : affineCoordinateRing L N xi :=
  AdjoinRoot.of (branchEquation L N xi) X

abbrev affineOverlapRing (N : ℕ) (xi : ℚ) :=
  Localization.Away (affineBaseCoordinate L N xi)

def affineOverlapUnit (N : ℕ) (xi : ℚ) : (affineOverlapRing L N xi)ˣ :=
  Units.mkOfMulEqOne
    (algebraMap (affineCoordinateRing L N xi) (affineOverlapRing L N xi)
      (affineBaseCoordinate L N xi))
    (IsLocalization.Away.invSelf (affineBaseCoordinate L N xi))
    (IsLocalization.Away.mul_invSelf (affineBaseCoordinate L N xi))

def affineOverlapCoeff (N : ℕ) (xi : ℚ) : L →+* affineOverlapRing L N xi :=
  ((algebraMap (affineCoordinateRing L N xi) (affineOverlapRing L N xi)).comp
    (AdjoinRoot.of (branchEquation L N xi))).comp C

def affineOverlapRoot (N : ℕ) (xi : ℚ) : affineOverlapRing L N xi :=
  algebraMap (affineCoordinateRing L N xi) (affineOverlapRing L N xi)
    (AdjoinRoot.root (branchEquation L N xi))

theorem affine_overlap_relation (N : ℕ) (xi : ℚ) :
    (affineOverlapRoot L N xi)^2 =
      (Module42.manuscriptBranch L N xi).eval₂ (affineOverlapCoeff L N xi)
        (affineOverlapUnit L N xi : affineOverlapRing L N xi) := by
  let S := affineOverlapRing L N xi
  let j : Polynomial L →+* S :=
    (algebraMap (affineCoordinateRing L N xi) S).comp
      (AdjoinRoot.of (branchEquation L N xi))
  have he : j = Polynomial.eval₂RingHom (affineOverlapCoeff L N xi)
      (affineOverlapUnit L N xi : S) := by
    apply Polynomial.ringHom_ext
    · intro c
      change j (C c) = (Polynomial.eval₂RingHom (affineOverlapCoeff L N xi)
        (affineOverlapUnit L N xi : S)) (C c)
      rw [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      rfl
    · rw [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
      rfl
  have h := congrArg (algebraMap (affineCoordinateRing L N xi) S)
    (affine_branch_relation L N xi)
  rw [map_pow,AdjoinRoot.algebraMap_eq] at h
  change (affineOverlapRoot L N xi)^2 = j (Module42.manuscriptBranch L N xi) at h
  rw [he] at h
  exact h

def infinityToAffineOverlap (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2) :
    infinityCoordinateRing L N xi →+* affineOverlapRing L N xi :=
  infinity_overlap_hom (affineOverlapCoeff L N xi) N g xi hd
    (affineOverlapUnit L N xi) (affineOverlapRoot L N xi) (affine_overlap_relation L N xi)

theorem infinity_coordinate_isUnit_on_overlap (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2) :
    IsUnit (infinityToAffineOverlap L N g xi hd
      (AdjoinRoot.of (infinityEquation L N xi) X)) := by
  unfold infinityToAffineOverlap
  rw [(infinity_overlap_hom_coordinates _ N g xi hd _ _ _).2]
  exact (affineOverlapUnit L N xi)⁻¹ |>.isUnit

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_overlap_relation
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_coordinate_isUnit_on_overlap


/-! The inverse coordinate substitution does not require the reversed
polynomial to retain its original degree (its degree can drop when
the original constant coefficient is zero). Use the degree of f
throughout, and construct both localized chart homomorphisms. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable {L S : Type*} [Field L] [CommRing S]

theorem forward_equation_on_unit_overlap
    (i : L →+* S) (f : Polynomial L) (g : ℕ)
    (hd : f.natDegree = 2*g+2)
    (z : Sˣ) (w : S) (hw : w^2 = f.reverse.eval₂ i (z : S)) :
    (w*(↑z⁻¹ : S)^(g+1))^2 = f.eval₂ i (↑z⁻¹ : S) := by
  letI : Invertible (↑z⁻¹ : S) := (z⁻¹).invertible
  have hrev := Polynomial.eval₂_reverse_mul_pow i (↑z⁻¹ : S) f
  rw [invOf_units,inv_inv,hd] at hrev
  have he : (g+1)*2 = 2*g+2 := by omega
  rw [mul_pow,← pow_mul,he,hw]
  exact hrev

def affine_overlap_hom (i : L →+* S) (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (z : Sˣ) (w : S)
    (hw : w^2 = (infinityBranch (L := L) N xi).eval₂ i (z : S)) :
    affineCoordinateRing L N xi →+* S :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom i (↑z⁻¹ : S))
    (w*(↑z⁻¹ : S)^(g+1)) (by
      unfold branchEquation
      simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
        Polynomial.eval₂_C,Polynomial.coe_eval₂RingHom]
      exact sub_eq_zero.mpr (forward_equation_on_unit_overlap i _ g hd z w hw))

theorem affine_overlap_hom_coordinates (i : L →+* S) (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
    (z : Sˣ) (w : S)
    (hw : w^2 = (infinityBranch (L := L) N xi).eval₂ i (z : S)) :
    affine_overlap_hom i N g xi hd z w hw
      (AdjoinRoot.root (branchEquation L N xi)) = w*(↑z⁻¹ : S)^(g+1) ∧
    affine_overlap_hom i N g xi hd z w hw
      (AdjoinRoot.of (branchEquation L N xi) X) = (↑z⁻¹ : S) := by
  constructor <;> simp [affine_overlap_hom]

variable (L) in
def infinityBaseCoordinate (N : ℕ) (xi : ℚ) : infinityCoordinateRing L N xi :=
  AdjoinRoot.of (infinityEquation L N xi) X

variable (L) in
abbrev infinityOverlapRing (N : ℕ) (xi : ℚ) :=
  Localization.Away (infinityBaseCoordinate L N xi)

variable (L) in
def infinityOverlapUnit (N : ℕ) (xi : ℚ) : (infinityOverlapRing L N xi)ˣ :=
  Units.mkOfMulEqOne
    (algebraMap (infinityCoordinateRing L N xi) (infinityOverlapRing L N xi)
      (infinityBaseCoordinate L N xi))
    (IsLocalization.Away.invSelf (infinityBaseCoordinate L N xi))
    (IsLocalization.Away.mul_invSelf (infinityBaseCoordinate L N xi))

variable (L) in
def infinityOverlapCoeff (N : ℕ) (xi : ℚ) : L →+* infinityOverlapRing L N xi :=
  ((algebraMap (infinityCoordinateRing L N xi) (infinityOverlapRing L N xi)).comp
    (AdjoinRoot.of (infinityEquation L N xi))).comp C

variable (L) in
def infinityOverlapRoot (N : ℕ) (xi : ℚ) : infinityOverlapRing L N xi :=
  algebraMap (infinityCoordinateRing L N xi) (infinityOverlapRing L N xi)
    (AdjoinRoot.root (infinityEquation L N xi))

theorem infinity_overlap_relation (N : ℕ) (xi : ℚ) :
    (infinityOverlapRoot L N xi)^2 =
      (infinityBranch (L := L) N xi).eval₂ (infinityOverlapCoeff L N xi)
        (infinityOverlapUnit L N xi : infinityOverlapRing L N xi) := by
  let S := infinityOverlapRing L N xi
  let j : Polynomial L →+* S :=
    (algebraMap (infinityCoordinateRing L N xi) S).comp
      (AdjoinRoot.of (infinityEquation L N xi))
  have he : j = Polynomial.eval₂RingHom (infinityOverlapCoeff L N xi)
      (infinityOverlapUnit L N xi : S) := by
    apply Polynomial.ringHom_ext
    · intro c
      change j (C c) = (Polynomial.eval₂RingHom (infinityOverlapCoeff L N xi)
        (infinityOverlapUnit L N xi : S)) (C c)
      rw [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      rfl
    · rw [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
      rfl
  have h := AdjoinRoot.eval₂_root (infinityEquation L N xi)
  unfold infinityEquation at h
  simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  have h' := congrArg (algebraMap (infinityCoordinateRing L N xi) S)
    (sub_eq_zero.mp h)
  change (algebraMap (infinityCoordinateRing L N xi) S)
    (AdjoinRoot.root (infinityEquation L N xi) ^ 2) =
      j (infinityBranch (L := L) N xi) at h'
  calc
    (infinityOverlapRoot L N xi)^2 =
        (algebraMap (infinityCoordinateRing L N xi) S)
          (AdjoinRoot.root (infinityEquation L N xi) ^ 2) :=
      (map_pow (algebraMap (infinityCoordinateRing L N xi) S) _ 2).symm
    _ = j (infinityBranch (L := L) N xi) := h'
    _ = _ := by rw [he]; rfl

variable (L) in
def affineToInfinityOverlap (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2) :
    affineCoordinateRing L N xi →+* infinityOverlapRing L N xi :=
  affine_overlap_hom (infinityOverlapCoeff L N xi) N g xi hd
    (infinityOverlapUnit L N xi) (infinityOverlapRoot L N xi) (infinity_overlap_relation N xi)

theorem affine_coordinate_isUnit_on_overlap (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2) :
    IsUnit (affineToInfinityOverlap L N g xi hd (affineBaseCoordinate L N xi)) := by
  unfold affineToInfinityOverlap affineBaseCoordinate
  rw [(affine_overlap_hom_coordinates _ N g xi hd _ _ _).2]
  exact (infinityOverlapUnit L N xi)⁻¹ |>.isUnit

variable (L) in
def infinityOverlapToAffineOverlap (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2) :
    infinityOverlapRing L N xi →+* affineOverlapRing L N xi :=
  IsLocalization.Away.lift (infinityBaseCoordinate L N xi)
    (infinity_coordinate_isUnit_on_overlap L N g xi hd)

variable (L) in
def affineOverlapToInfinityOverlap (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2) :
    affineOverlapRing L N xi →+* infinityOverlapRing L N xi :=
  IsLocalization.Away.lift (affineBaseCoordinate L N xi)
    (affine_coordinate_isUnit_on_overlap N g xi hd)

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.forward_equation_on_unit_overlap
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_overlap_relation
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinityOverlapToAffineOverlap
#print axioms PaperIIClean.Manuscript.ToricGeometry.affineOverlapToInfinityOverlap


/-! The two transition maps on the actual localized coordinate rings
are inverse. The proof checks the scalar, base-coordinate and
quadratic-root generators, then uses the localization universal
property; it does not assume a gluing isomorphism. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable {L : Type*} [Field L]

theorem localized_quadratic_chart_hom_ext
    {P : Polynomial (Polynomial L)} {S : Type*} [CommRing S]
    {f h : Localization.Away (AdjoinRoot.of P X) →+* S}
    (hc : ∀ c : L, f (algebraMap _ _ (AdjoinRoot.of P (C c))) =
      h (algebraMap _ _ (AdjoinRoot.of P (C c))))
    (hz : f (algebraMap _ _ (AdjoinRoot.of P X)) =
      h (algebraMap _ _ (AdjoinRoot.of P X)))
    (hw : f (algebraMap _ _ (AdjoinRoot.root P)) =
      h (algebraMap _ _ (AdjoinRoot.root P))) : f = h := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (AdjoinRoot.of P X))
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · exact hc
    · exact hz
  · exact hw

theorem ringHom_maps_inverse_unit {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (u : Sˣ) (v : Tˣ)
    (h : f (u : S) = (↑v⁻¹ : T)) :
    f (↑u⁻¹ : S) = (v : T) := by
  have he : Units.map f u = v⁻¹ := Units.ext h
  have hi : Units.map f u⁻¹ = v := by
    rw [map_inv,he,inv_inv]
  exact congrArg (fun x : Tˣ => (x : T)) hi

theorem unit_transition_cancel {S : Type*} [CommRing S]
    (u : Sˣ) (w : S) (n : ℕ) :
    (w*(↑u⁻¹ : S)^n)*(u : S)^n = w := by
  rw [mul_assoc,← mul_pow,u.inv_mul,one_pow,mul_one]

variable (L)
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

local notation "A" => affineOverlapRing L N xi
local notation "B" => infinityOverlapRing L N xi
local notation "za" => affineOverlapUnit L N xi
local notation "zb" => infinityOverlapUnit L N xi
local notation "wa" => affineOverlapRoot L N xi
local notation "wb" => infinityOverlapRoot L N xi
local notation "ca" => affineOverlapCoeff L N xi
local notation "cb" => infinityOverlapCoeff L N xi
local notation "f" => affineOverlapToInfinityOverlap L N g xi hd
local notation "h" => infinityOverlapToAffineOverlap L N g xi hd

theorem affine_overlap_map_coeff (c : L) : f (ca c) = cb c := by
  change f (algebraMap _ _ (AdjoinRoot.of (branchEquation L N xi) (C c))) = cb c
  unfold affineOverlapToInfinityOverlap
  rw [IsLocalization.Away.lift_eq]
  simp [affineToInfinityOverlap,affine_overlap_hom]

theorem infinity_overlap_map_lift (x : infinityCoordinateRing L N xi) :
    h (algebraMap (infinityCoordinateRing L N xi) B x) =
      infinityToAffineOverlap L N g xi hd x := by
  exact IsLocalization.Away.lift_eq (infinityBaseCoordinate L N xi)
    (infinity_coordinate_isUnit_on_overlap L N g xi hd) x

theorem infinity_overlap_map_coeff (c : L) : h (cb c) = ca c := by
  change h (algebraMap _ _ (AdjoinRoot.of (infinityEquation L N xi) (C c))) = ca c
  rw [infinity_overlap_map_lift]
  simp [infinityToAffineOverlap,infinity_overlap_hom]

theorem affine_overlap_map_z : f (za : A) = (↑zb⁻¹ : B) := by
  change f (algebraMap _ _ (affineBaseCoordinate L N xi)) = _
  unfold affineOverlapToInfinityOverlap
  rw [IsLocalization.Away.lift_eq]
  exact (affine_overlap_hom_coordinates cb N g xi hd zb wb
    (infinity_overlap_relation (L := L) N xi)).2

theorem infinity_overlap_map_z : h (zb : B) = (↑za⁻¹ : A) := by
  change h (algebraMap _ _ (infinityBaseCoordinate L N xi)) = _
  rw [infinity_overlap_map_lift]
  exact (infinity_overlap_hom_coordinates ca N g xi hd za wa
    (affine_overlap_relation L N xi)).2

theorem affine_overlap_map_w : f wa = wb*(↑zb⁻¹ : B)^(g+1) := by
  unfold affineOverlapRoot affineOverlapToInfinityOverlap
  rw [IsLocalization.Away.lift_eq]
  exact (affine_overlap_hom_coordinates cb N g xi hd zb wb
    (infinity_overlap_relation (L := L) N xi)).1

theorem infinity_overlap_map_w : h wb = wa*(↑za⁻¹ : A)^(g+1) := by
  unfold infinityOverlapRoot
  rw [infinity_overlap_map_lift]
  exact (infinity_overlap_hom_coordinates ca N g xi hd za wa
    (affine_overlap_relation L N xi)).1

theorem affine_overlap_transition_inverse :
    RingHom.comp h f = RingHom.id A := by
  have hi := ringHom_maps_inverse_unit h zb za
    (infinity_overlap_map_z L N g xi hd)
  apply localized_quadratic_chart_hom_ext (P := branchEquation L N xi)
  · intro c
    change h (f (ca c)) = ca c
    rw [affine_overlap_map_coeff,infinity_overlap_map_coeff]
  · change h (f (za : A)) = (za : A)
    rw [affine_overlap_map_z,hi]
  · change h (f wa) = wa
    rw [affine_overlap_map_w,map_mul,map_pow,infinity_overlap_map_w,hi]
    exact unit_transition_cancel za wa (g+1)

theorem infinity_overlap_transition_inverse :
    RingHom.comp f h = RingHom.id B := by
  have hi := ringHom_maps_inverse_unit f za zb
    (affine_overlap_map_z L N g xi hd)
  apply localized_quadratic_chart_hom_ext (P := infinityEquation L N xi)
  · intro c
    change f (h (cb c)) = cb c
    rw [infinity_overlap_map_coeff,affine_overlap_map_coeff]
  · change f (h (zb : B)) = (zb : B)
    rw [infinity_overlap_map_z,hi]
  · change f (h wb) = wb
    rw [infinity_overlap_map_w,map_mul,map_pow,affine_overlap_map_w,hi]
    exact unit_transition_cancel zb wb (g+1)

def chartOverlapRingEquiv : A ≃+* B :=
  { toFun := f
    invFun := h
    left_inv := fun x => RingHom.congr_fun (affine_overlap_transition_inverse L N g xi hd) x
    right_inv := fun x => RingHom.congr_fun (infinity_overlap_transition_inverse L N g xi hd) x
    map_mul' := map_mul f
    map_add' := map_add f }

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_overlap_transition_inverse
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_overlap_transition_inverse
#print axioms PaperIIClean.Manuscript.ToricGeometry.chartOverlapRingEquiv


/-! Two-chart gluing in the category of schemes. GlueData' has
conditions for three pairwise distinct indices only; these are
vacuous for Bool. The two open immersions identify the same actual
localized affine scheme in the two charts. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

universe uGlue

def twoOpenGlueData' {X Y O : Scheme.{uGlue}} (i : O ⟶ X) (j : O ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] :
    CategoryTheory.GlueData' Scheme.{uGlue} where
  J := ULift.{uGlue} Bool
  U := fun b => if b.down then Y else X
  V := fun _ _ _ => O
  f := fun b _ _ => by
    rcases b with ⟨b⟩
    cases b
    · exact i
    · exact j
  f_mono := by
    intro b c h
    rcases b with ⟨b⟩
    cases b <;> infer_instance
  f_hasPullback := by intros; infer_instance
  t := fun _ _ _ => 𝟙 O
  t' := by
    intro a b c hab hac hbc
    exfalso
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c <;> simp_all
  t_fac := by
    intro a b c hab hac hbc
    exfalso
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c <;> simp_all
  t_inv := by intros; simp
  cocycle := by
    intro a b c hab hac hbc
    exfalso
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c <;> simp_all

def twoOpenGlueData {X Y O : Scheme.{uGlue}} (i : O ⟶ X) (j : O ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] : Scheme.GlueData.{uGlue} where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (twoOpenGlueData' i j)
  f_open := by
    intro a b
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    cases a <;> cases b <;>
      simp [CategoryTheory.GlueData.ofGlueData',CategoryTheory.GlueData'.f',
        twoOpenGlueData'] <;> infer_instance

variable (L : Type*) [Field L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

def affineOverlapInclusion :
    Spec (CommRingCat.of (affineOverlapRing L N xi)) ⟶
      Spec (CommRingCat.of (affineCoordinateRing L N xi)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (affineCoordinateRing L N xi)
    (affineOverlapRing L N xi)))

def infinityOverlapInclusion :
    Spec (CommRingCat.of (infinityOverlapRing L N xi)) ⟶
      Spec (CommRingCat.of (infinityCoordinateRing L N xi)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (infinityCoordinateRing L N xi)
    (infinityOverlapRing L N xi)))

instance affineOverlapInclusion_open :
    IsOpenImmersion (affineOverlapInclusion L N xi) :=
  IsOpenImmersion.of_isLocalization (affineBaseCoordinate L N xi)

instance infinityOverlapInclusion_open :
    IsOpenImmersion (infinityOverlapInclusion L N xi) :=
  IsOpenImmersion.of_isLocalization (infinityBaseCoordinate L N xi)

def overlapSpecIso :
    Spec (CommRingCat.of (affineOverlapRing L N xi)) ≅
      Spec (CommRingCat.of (infinityOverlapRing L N xi)) :=
  Scheme.Spec.mapIso (chartOverlapRingEquiv L N g xi hd).toCommRingCatIso.symm.op

def commonOverlapInfinity :
    Spec (CommRingCat.of (affineOverlapRing L N xi)) ⟶
      Spec (CommRingCat.of (infinityCoordinateRing L N xi)) :=
  (overlapSpecIso L N g xi hd).hom ≫ infinityOverlapInclusion L N xi

instance commonOverlapInfinity_open :
    IsOpenImmersion (commonOverlapInfinity L N g xi hd) := by
  unfold commonOverlapInfinity
  infer_instance

def quotientCurveGlueData : Scheme.GlueData :=
  twoOpenGlueData (affineOverlapInclusion L N xi) (commonOverlapInfinity L N g xi hd)

def gluedQuotientCurve : Scheme :=
  (quotientCurveGlueData L N g xi hd).glued

theorem glued_quotient_chart_cover :
    ∀ x : gluedQuotientCurve L N g xi hd,
      ∃ (i : (quotientCurveGlueData L N g xi hd).J)
        (y : (quotientCurveGlueData L N g xi hd).U i),
        (quotientCurveGlueData L N g xi hd).ι i y = x :=
  (quotientCurveGlueData L N g xi hd).ι_jointly_surjective

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.gluedQuotientCurve
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_quotient_chart_cover


/-! Compute the Laurent-coefficient cokernel of the odd summand
of the two-chart Cech differential. The affine summand has
exponents >=0 and the infinity summand <=-(g+1). Their quotient
has precisely the g remaining coefficients. The comparison with
the actual sheaf cohomology is a separate geometric obligation. -/
namespace PaperIIClean.Manuscript.ToricGeometry
noncomputable section
variable (L : Type*) [Field L]

def cechLaurentGap (g : ℕ) : Set ℤ :=
  {n | -(g : ℤ) ≤ n ∧ n < 0}

def cechLaurentGapIndex (g : ℕ) : cechLaurentGap g ≃ Fin g where
  toFun n := ⟨Int.toNat (-n.val-1),by
    have hn := n.property
    change -(g : ℤ) ≤ n.val ∧ n.val < 0 at hn
    omega⟩
  invFun i := ⟨-(i.val : ℤ)-1,by
    change -(g : ℤ) ≤ -(i.val : ℤ)-1 ∧ -(i.val : ℤ)-1 < 0
    have hi := i.isLt
    omega⟩
  left_inv n := by
    apply Subtype.ext
    have hn := n.property
    change -(g : ℤ) ≤ n.val ∧ n.val < 0 at hn
    change -((Int.toNat (-n.val-1) : ℕ) : ℤ)-1 = n.val
    omega
  right_inv i := by
    apply Fin.ext
    change Int.toNat (-(-(i.val : ℤ)-1)-1) = i.val
    omega

def cechOddImage (g : ℕ) : Submodule L (ℤ →₀ L) :=
  Finsupp.supported L L {n : ℤ | 0 ≤ n} ⊔
    Finsupp.supported L L {n : ℤ | n ≤ -(g : ℤ)-1}

def cechGapProjection (g : ℕ) :
    (ℤ →₀ L) →ₗ[L] Finsupp.supported L L (cechLaurentGap g) :=
  by classical exact Finsupp.restrictDom L L (cechLaurentGap g)

theorem cech_gap_projection_surjective (g : ℕ) :
    Function.Surjective (cechGapProjection L g) := by
  classical
  intro y
  refine ⟨y.val,?_⟩
  exact LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (M := L) (R := L)
    (cechLaurentGap g)) y

theorem cech_gap_projection_kernel (g : ℕ) :
    LinearMap.ker (cechGapProjection L g) = cechOddImage L g := by
  classical
  unfold cechOddImage
  rw [← Finsupp.supported_union]
  have hset : {n : ℤ | 0 ≤ n} ∪ {n : ℤ | n ≤ -(g : ℤ)-1} =
      (cechLaurentGap g)ᶜ := by
    ext n
    change (0 ≤ n ∨ n ≤ -(g : ℤ)-1) ↔ ¬ (-(g : ℤ) ≤ n ∧ n < 0)
    omega
  rw [hset]
  ext x
  rw [LinearMap.mem_ker,Finsupp.mem_supported']
  change cechGapProjection L g x = 0 ↔ ∀ n ∉ (cechLaurentGap g)ᶜ, x n = 0
  constructor
  · intro hx n hn
    have hm : n ∈ cechLaurentGap g := by simpa using hn
    have h := congrArg (fun y : Finsupp.supported L L (cechLaurentGap g) =>
      (y.val : ℤ →₀ L) n) hx
    simpa [cechGapProjection,Finsupp.restrictDom_apply,Finsupp.filter_apply,hm] using h
  · intro hx
    apply Subtype.ext
    ext n
    by_cases hn : n ∈ cechLaurentGap g
    · have hh := hx n (by simpa using hn)
      simp [cechGapProjection,Finsupp.restrictDom_apply,Finsupp.filter_apply,hn,hh]
    · simp [cechGapProjection,Finsupp.restrictDom_apply,Finsupp.filter_apply,hn]

def cechGapSupportedEquiv (g : ℕ) :
    Finsupp.supported L L (cechLaurentGap g) ≃ₗ[L] (↥(cechLaurentGap g) →₀ L) :=
  Finsupp.supportedEquivFinsupp (M := L) (R := L) (cechLaurentGap g)

def cechGapIndexEquiv (g : ℕ) :
    (↥(cechLaurentGap g) →₀ L) ≃ₗ[L] (Fin g →₀ L) :=
  Finsupp.domLCongr (M := L) (R := L) (cechLaurentGapIndex g)

/-- Isolate the generic first isomorphism theorem before specializing
to the computationally large Finsupp submodule. -/
theorem cech_quotient_equiv_nonempty {K M W : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]
    (P : Submodule K M) (f : M →ₗ[K] W)
    (hf : Function.Surjective f) (hk : LinearMap.ker f = P) :
    Nonempty ((M ⧸ P) ≃ₗ[K] W) := by
  subst P
  exact ⟨f.quotKerEquivOfSurjective hf⟩

set_option maxHeartbeats 10000000 in
theorem cech_gap_quotient_nonempty (g : ℕ) :
    Nonempty (((ℤ →₀ L) ⧸ cechOddImage L g) ≃ₗ[L]
      Finsupp.supported L L (cechLaurentGap g)) := by
  -- Elaborate the generic theorem without an expected type before checking
  -- its conclusion against the concrete supported Finsupp quotient.
  have h := @cech_quotient_equiv_nonempty L (ℤ →₀ L)
    (↥(Finsupp.supported L L (cechLaurentGap g)))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (cechOddImage L g) (cechGapProjection L g)
    (cech_gap_projection_surjective L g) (cech_gap_projection_kernel L g)
  exact h

def cechOddCokernelEquiv (g : ℕ) :
    ((ℤ →₀ L) ⧸ cechOddImage L g) ≃ₗ[L] (Fin g →₀ L) :=
  (Classical.choice (cech_gap_quotient_nonempty L g)).trans
    ((cechGapSupportedEquiv L g).trans (cechGapIndexEquiv L g))

theorem cech_odd_cokernel_dimension (g : ℕ) :
    Module.finrank L ((ℤ →₀ L) ⧸ cechOddImage L g) = g := by
  calc
    Module.finrank L ((ℤ →₀ L) ⧸ cechOddImage L g) =
        Module.finrank L (Fin g →₀ L) := LinearEquiv.finrank_eq (cechOddCokernelEquiv L g)
    _ = g := by simp

theorem cech_even_image_top :
    Finsupp.supported L L {n : ℤ | 0 ≤ n} ⊔
      Finsupp.supported L L {n : ℤ | n ≤ 0} = ⊤ := by
  rw [← Finsupp.supported_union]
  have h : {n : ℤ | 0 ≤ n} ∪ {n : ℤ | n ≤ 0} = Set.univ := by
    ext n
    simp only [Set.mem_union,Set.mem_setOf_eq,Set.mem_univ,iff_true]
    omega
  rw [h,Finsupp.supported_univ]

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.cech_odd_cokernel_dimension
#print axioms PaperIIClean.Manuscript.ToricGeometry.cech_even_image_top


/-! Construct the base projective-line charts by the same gluing
method, with Laurent base coordinate inverted on their intersection.
This gives the target scheme for the finite double-cover morphism.
The identification with Mathlib's projective spectrum and the
glued finite-cover morphism are not asserted in this section. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable (L : Type*) [Field L]

abbrev baseLaurentRing := Localization.Away (X : Polynomial L)

def baseLaurentUnit : (baseLaurentRing L)ˣ :=
  Units.mkOfMulEqOne
    (algebraMap (Polynomial L) (baseLaurentRing L) X)
    (IsLocalization.Away.invSelf (X : Polynomial L))
    (IsLocalization.Away.mul_invSelf (X : Polynomial L))

def baseLaurentCoeff : L →+* baseLaurentRing L :=
  (algebraMap (Polynomial L) (baseLaurentRing L)).comp C

def baseInversionPolynomial : Polynomial L →+* baseLaurentRing L :=
  Polynomial.eval₂RingHom (baseLaurentCoeff L) (↑(baseLaurentUnit L)⁻¹)

theorem baseInversionPolynomial_X :
    baseInversionPolynomial L X = (↑(baseLaurentUnit L)⁻¹ : baseLaurentRing L) := by
  simp [baseInversionPolynomial]

def baseLaurentInversion : baseLaurentRing L →+* baseLaurentRing L :=
  IsLocalization.Away.lift (X : Polynomial L) (g := baseInversionPolynomial L)
    (by rw [baseInversionPolynomial_X]; exact (baseLaurentUnit L)⁻¹ |>.isUnit)

theorem baseLaurentInversion_coeff (c : L) :
    baseLaurentInversion L (baseLaurentCoeff L c) = baseLaurentCoeff L c := by
  change baseLaurentInversion L (algebraMap _ _ (C c)) = _
  unfold baseLaurentInversion
  rw [IsLocalization.Away.lift_eq]
  simp [baseInversionPolynomial]

theorem baseLaurentInversion_unit :
    baseLaurentInversion L (baseLaurentUnit L : baseLaurentRing L) =
      (↑(baseLaurentUnit L)⁻¹ : baseLaurentRing L) := by
  change baseLaurentInversion L (algebraMap _ _ X) = _
  unfold baseLaurentInversion
  rw [IsLocalization.Away.lift_eq,baseInversionPolynomial_X]

theorem baseLaurentInversion_square :
    (baseLaurentInversion L).comp (baseLaurentInversion L) =
      RingHom.id (baseLaurentRing L) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : Polynomial L))
  apply Polynomial.ringHom_ext
  · intro c
    change baseLaurentInversion L (baseLaurentInversion L (baseLaurentCoeff L c)) =
      baseLaurentCoeff L c
    rw [baseLaurentInversion_coeff,baseLaurentInversion_coeff]
  · change baseLaurentInversion L
      (baseLaurentInversion L (baseLaurentUnit L : baseLaurentRing L)) =
      (baseLaurentUnit L : baseLaurentRing L)
    rw [baseLaurentInversion_unit]
    exact ringHom_maps_inverse_unit (baseLaurentInversion L) (baseLaurentUnit L)
      (baseLaurentUnit L) (baseLaurentInversion_unit L)

def baseLaurentInversionEquiv : baseLaurentRing L ≃+* baseLaurentRing L where
  toFun := baseLaurentInversion L
  invFun := baseLaurentInversion L
  left_inv := fun x => RingHom.congr_fun (baseLaurentInversion_square L) x
  right_inv := fun x => RingHom.congr_fun (baseLaurentInversion_square L) x
  map_mul' := map_mul (baseLaurentInversion L)
  map_add' := map_add (baseLaurentInversion L)

def baseOverlapInclusion :
    Spec (CommRingCat.of (baseLaurentRing L)) ⟶ Spec (CommRingCat.of (Polynomial L)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial L) (baseLaurentRing L)))

instance baseOverlapInclusion_open : IsOpenImmersion (baseOverlapInclusion L) :=
  IsOpenImmersion.of_isLocalization (X : Polynomial L)

def baseOverlapInversionIso :
    Spec (CommRingCat.of (baseLaurentRing L)) ≅ Spec (CommRingCat.of (baseLaurentRing L)) :=
  Scheme.Spec.mapIso (baseLaurentInversionEquiv L).toCommRingCatIso.op

def baseOverlapInclusionInfinity :
    Spec (CommRingCat.of (baseLaurentRing L)) ⟶ Spec (CommRingCat.of (Polynomial L)) :=
  (baseOverlapInversionIso L).hom ≫ baseOverlapInclusion L

instance baseOverlapInclusionInfinity_open :
    IsOpenImmersion (baseOverlapInclusionInfinity L) := by
  unfold baseOverlapInclusionInfinity
  infer_instance

def projectiveLineGlueData : Scheme.GlueData :=
  twoOpenGlueData (baseOverlapInclusion L) (baseOverlapInclusionInfinity L)

def gluedProjectiveLine : Scheme := (projectiveLineGlueData L).glued

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.baseLaurentInversion_square
#print axioms PaperIIClean.Manuscript.ToricGeometry.gluedProjectiveLine


/-! Compatibility of the two cover maps over the Laurent overlap.
The map of the glued quotient scheme to the glued projective line
is constructed by the multicoequalizer universal property. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

universe uGlue

/-- Cancellation of overlap transports in an arbitrary category, before
specialization to the computationally large scheme gluing data. -/
theorem overlap_transport_cancel {C : Type*} [Category C]
    {A B A' B' U V Z : C}
    (e : A ≅ A') (e' : B ≅ B')
    (f : A' ⟶ U) (j : B' ⟶ V) (t : A' ⟶ B')
    (u : U ⟶ Z) (v : V ⟶ Z) :
    (e.hom ≫ f) ≫ u = (e.hom ≫ t ≫ e'.inv) ≫ (e'.hom ≫ j) ≫ v ↔
      f ≫ u = t ≫ j ≫ v := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, cancel_epi]

set_option maxHeartbeats 1000000 in
/-- For distinct indices the ordinary compatibility equation of GlueData'
is equivalent to that of GlueData. Keep the two source transports as
explicit isomorphisms instead of relying on definitional reduction of
the classical decidability instance in ofGlueData'. -/
theorem glueData'_compat_iff {Z : Scheme.{uGlue}}
    (D' : CategoryTheory.GlueData' Scheme.{uGlue})
    (k : ∀ a : D'.J, D'.U a ⟶ Z) (a b : D'.J) (hab : a ≠ b) :
    let D := CategoryTheory.GlueData.ofGlueData' D'
    D.f a b ≫ k a = D.t a b ≫ D.f b a ≫ k b ↔
      D'.f a b hab ≫ k a = D'.t a b hab ≫ D'.f b a hab.symm ≫ k b := by
  classical
  let D := CategoryTheory.GlueData.ofGlueData' D'
  change D.f a b ≫ k a = D.t a b ≫ D.f b a ≫ k b ↔ _
  let e : D.V (a,b) ≅ D'.V a b hab :=
    eqToIso (by exact dite_eq_right hab)
  let e' : D.V (b,a) ≅ D'.V b a hab.symm :=
    eqToIso (by exact dite_eq_right hab.symm)
  have hf : D.f a b = e.hom ≫ D'.f a b hab := by
    simp only [D,e,CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f',dif_neg hab,eqToIso.hom]
  have hf' : D.f b a = e'.hom ≫ D'.f b a hab.symm := by
    simp only [D,e',CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f',dif_neg hab.symm,eqToIso.hom]
  have ht : D.t a b = e.hom ≫ D'.t a b hab ≫ e'.inv := by
    simp only [D,e,e',CategoryTheory.GlueData.ofGlueData',
      dif_neg hab,eqToIso.hom,eqToIso.inv]
  rw [hf,hf',ht]
  exact overlap_transport_cancel e e' (D'.f a b hab)
    (D'.f b a hab.symm) (D'.t a b hab) (k a) (k b)

set_option maxHeartbeats 1000000 in
def twoOpenGlueMap {X Y O Z : Scheme.{uGlue}} (i : O ⟶ X) (j : O ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (f : X ⟶ Z) (h : Y ⟶ Z) (hc : i ≫ f = j ≫ h) :
    (twoOpenGlueData i j).glued ⟶ Z := by
  let D := twoOpenGlueData i j
  let k : ∀ a : D.J, D.U a ⟶ Z := by
    rintro ⟨b⟩
    cases b
    · exact f
    · exact h
  refine Multicoequalizer.desc D.toGlueData.diagram Z k ?_
  rintro ⟨a,b⟩
  change D.f a b ≫ k a = (D.t a b ≫ D.f b a) ≫ k b
  rw [Category.assoc]
  by_cases hab : a = b
  · subst b
    rw [D.toGlueData.t_id,Category.id_comp]
  · apply (glueData'_compat_iff (twoOpenGlueData' i j) k a b hab).2
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    cases a <;> cases b
    · exact (hab rfl).elim
    · change i ≫ f = (𝟙 O) ≫ j ≫ h
      simpa only [Category.id_comp] using hc
    · change j ≫ h = (𝟙 O) ≫ i ≫ f
      simpa only [Category.id_comp] using hc.symm
    · exact (hab rfl).elim

/-- Compatibility of the two actual open inclusions into the glued scheme. -/
theorem twoOpenGlue_condition {X Y O : Scheme.{uGlue}} (i : O ⟶ X) (j : O ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] :
    i ≫ (twoOpenGlueData i j).ι (ULift.up false) =
      j ≫ (twoOpenGlueData i j).ι (ULift.up true) := by
  let D := twoOpenGlueData i j
  have hn : (ULift.up false : D.J) ≠ ULift.up true := by decide
  have hh := (D.glue_condition (ULift.up false) (ULift.up true)).symm
  have h' := (glueData'_compat_iff (twoOpenGlueData' i j)
    (fun a => D.ι a) (ULift.up false) (ULift.up true) hn).1 hh
  change i ≫ D.ι (ULift.up false) =
    (𝟙 O) ≫ j ≫ D.ι (ULift.up true) at h'
  simpa only [Category.id_comp] using h'


variable (L : Type*) [Field L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

local notation "A" => affineOverlapRing L N xi
local notation "B" => infinityOverlapRing L N xi
local notation "P" => Polynomial L

def baseToAffinePolynomial : P →+* A :=
  (algebraMap (affineCoordinateRing L N xi) A).comp
    (AdjoinRoot.of (branchEquation L N xi))

def baseLaurentToAffineOverlap : baseLaurentRing L →+* A :=
  IsLocalization.Away.lift (X : P) (g := baseToAffinePolynomial L N xi)
    (show IsUnit (affineOverlapUnit L N xi : A) from
      (affineOverlapUnit L N xi).isUnit)

theorem baseLaurentToAffineOverlap_coeff (c : L) :
    baseLaurentToAffineOverlap L N xi (baseLaurentCoeff L c) =
      affineOverlapCoeff L N xi c := by
  change baseLaurentToAffineOverlap L N xi (algebraMap P _ (C c)) = _
  exact IsLocalization.Away.lift_eq (X : P) (g := baseToAffinePolynomial L N xi)
    ((affineOverlapUnit L N xi).isUnit) (C c)

theorem baseLaurentToAffineOverlap_unit :
    baseLaurentToAffineOverlap L N xi (baseLaurentUnit L : baseLaurentRing L) =
      (affineOverlapUnit L N xi : A) := by
  change baseLaurentToAffineOverlap L N xi (algebraMap P _ X) = _
  exact IsLocalization.Away.lift_eq (X : P) (g := baseToAffinePolynomial L N xi)
    ((affineOverlapUnit L N xi).isUnit) X

theorem baseLaurentToAffineOverlap_inv :
    baseLaurentToAffineOverlap L N xi (↑(baseLaurentUnit L)⁻¹ : baseLaurentRing L) =
      (↑(affineOverlapUnit L N xi)⁻¹ : A) := by
  apply ringHom_maps_inverse_unit
    (baseLaurentToAffineOverlap L N xi) (baseLaurentUnit L)
    (affineOverlapUnit L N xi)⁻¹
  simpa only [inv_inv] using baseLaurentToAffineOverlap_unit L N xi

theorem affine_base_overlap_ring_commutes :
    (baseLaurentToAffineOverlap L N xi).comp (algebraMap P (baseLaurentRing L)) =
      baseToAffinePolynomial L N xi := by
  exact IsLocalization.Away.lift_comp (X : P) (g := baseToAffinePolynomial L N xi)
    ((affineOverlapUnit L N xi).isUnit)

theorem infinity_base_overlap_ring_commutes :
    (infinityOverlapToAffineOverlap L N g xi hd).comp
      ((algebraMap (infinityCoordinateRing L N xi) B).comp
        (AdjoinRoot.of (infinityEquation L N xi))) =
    (baseLaurentToAffineOverlap L N xi).comp
      ((baseLaurentInversion L).comp (algebraMap P (baseLaurentRing L))) := by
  apply Polynomial.ringHom_ext
  · intro c
    change infinityOverlapToAffineOverlap L N g xi hd
        (infinityOverlapCoeff L N xi c) =
      baseLaurentToAffineOverlap L N xi (baseLaurentInversion L (baseLaurentCoeff L c))
    rw [infinity_overlap_map_coeff,baseLaurentInversion_coeff,baseLaurentToAffineOverlap_coeff]
  · change infinityOverlapToAffineOverlap L N g xi hd
        (infinityOverlapUnit L N xi : B) =
      baseLaurentToAffineOverlap L N xi (baseLaurentInversion L (baseLaurentUnit L : baseLaurentRing L))
    rw [infinity_overlap_map_z,baseLaurentInversion_unit,baseLaurentToAffineOverlap_inv]

def overlapCoverMap :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (baseLaurentRing L)) :=
  Spec.map (CommRingCat.ofHom (baseLaurentToAffineOverlap L N xi))

theorem affine_base_overlap_commutes :
    affineOverlapInclusion L N xi ≫ affineCoverMap L N xi =
      overlapCoverMap L N xi ≫ baseOverlapInclusion L := by
  have he := congrArg (fun f : P →+* A => Spec.map (CommRingCat.ofHom f))
    (affine_base_overlap_ring_commutes L N xi)
  simpa only [baseToAffinePolynomial,affineOverlapInclusion,affineCoverMap,
    overlapCoverMap,baseOverlapInclusion,AdjoinRoot.algebraMap_eq,
    CommRingCat.ofHom_comp,Spec.map_comp] using he.symm

theorem infinity_base_overlap_commutes :
    commonOverlapInfinity L N g xi hd ≫ infinityCoverMap L N xi =
      overlapCoverMap L N xi ≫ baseOverlapInclusionInfinity L := by
  have he := congrArg (fun f : P →+* A => Spec.map (CommRingCat.ofHom f))
    (infinity_base_overlap_ring_commutes L N g xi hd)
  change Spec.map (CommRingCat.ofHom (infinityOverlapToAffineOverlap L N g xi hd)) ≫
      infinityOverlapInclusion L N xi ≫ infinityCoverMap L N xi =
    overlapCoverMap L N xi ≫ Spec.map (CommRingCat.ofHom (baseLaurentInversion L)) ≫
      baseOverlapInclusion L
  simpa only [infinityOverlapInclusion,infinityCoverMap,overlapCoverMap,
    baseOverlapInclusion,AdjoinRoot.algebraMap_eq,CommRingCat.ofHom_comp,
    Spec.map_comp,Category.assoc] using he

def gluedDoubleCoverMap :
    gluedQuotientCurve L N g xi hd ⟶ gluedProjectiveLine L :=
  twoOpenGlueMap (affineOverlapInclusion L N xi) (commonOverlapInfinity L N g xi hd)
    (affineCoverMap L N xi ≫ (projectiveLineGlueData L).ι (ULift.up false))
    (infinityCoverMap L N xi ≫ (projectiveLineGlueData L).ι (ULift.up true)) (by
      have hbase : baseOverlapInclusion L ≫ (projectiveLineGlueData L).ι (ULift.up false) =
          baseOverlapInclusionInfinity L ≫ (projectiveLineGlueData L).ι (ULift.up true) := by
        exact twoOpenGlue_condition (baseOverlapInclusion L) (baseOverlapInclusionInfinity L)
      let a := (projectiveLineGlueData L).ι (ULift.up false)
      let b := (projectiveLineGlueData L).ι (ULift.up true)
      have ha := affine_base_overlap_commutes L N xi
      have hb := infinity_base_overlap_commutes L N g xi hd
      calc
        affineOverlapInclusion L N xi ≫ (affineCoverMap L N xi ≫ a) =
            (affineOverlapInclusion L N xi ≫ affineCoverMap L N xi) ≫ a :=
          (Category.assoc _ _ _).symm
        _ = (overlapCoverMap L N xi ≫ baseOverlapInclusion L) ≫ a :=
          congrArg (fun k => k ≫ a) ha
        _ = overlapCoverMap L N xi ≫ (baseOverlapInclusion L ≫ a) :=
          Category.assoc _ _ _
        _ = overlapCoverMap L N xi ≫ (baseOverlapInclusionInfinity L ≫ b) :=
          congrArg (fun k => overlapCoverMap L N xi ≫ k) hbase
        _ = (overlapCoverMap L N xi ≫ baseOverlapInclusionInfinity L) ≫ b :=
          (Category.assoc _ _ _).symm
        _ = (commonOverlapInfinity L N g xi hd ≫ infinityCoverMap L N xi) ≫ b :=
          congrArg (fun k => k ≫ b) hb.symm
        _ = commonOverlapInfinity L N g xi hd ≫ (infinityCoverMap L N xi ≫ b) :=
          Category.assoc _ _ _)


end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_base_overlap_commutes
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_base_overlap_commutes
#print axioms PaperIIClean.Manuscript.ToricGeometry.gluedDoubleCoverMap

/-! The actual chart restrictions of the glued morphism, the inverse-image
identities on the localized affine charts, and the Zariski-local
finiteness argument. The overlap identities use the coordinate rings of
the already constructed double cover, not an abstract curve hypothesis. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe uGlue

set_option maxHeartbeats 2000000 in
theorem twoOpenGlueMap_left {X Y O Z : Scheme.{uGlue}} (i : O ⟶ X) (j : O ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (f : X ⟶ Z) (h : Y ⟶ Z) (hc : i ≫ f = j ≫ h) :
    (twoOpenGlueData i j).ι (ULift.up false) ≫ twoOpenGlueMap i j f h hc = f := by
  unfold twoOpenGlueMap
  apply Multicoequalizer.π_desc

set_option maxHeartbeats 2000000 in
theorem twoOpenGlueMap_right {X Y O Z : Scheme.{uGlue}} (i : O ⟶ X) (j : O ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (f : X ⟶ Z) (h : Y ⟶ Z) (hc : i ≫ f = j ≫ h) :
    (twoOpenGlueData i j).ι (ULift.up true) ≫ twoOpenGlueMap i j f h hc = h := by
  unfold twoOpenGlueMap
  apply Multicoequalizer.π_desc

/-- Localization away from the base coordinate commutes with preimage of
the corresponding principal open. -/
theorem localization_chart_preimage {R S : CommRingCat.{uGlue}} (f : R ⟶ S) (z : R) :
    (Spec.map f) ⁻¹ᵁ
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away z)))).opensRange =
      (Spec.map (CommRingCat.ofHom
        (algebraMap S (Localization.Away (f.hom z))))).opensRange := by
  rw [Scheme.Hom.opensRange_localizationAway, Scheme.Hom.opensRange_localizationAway]
  exact PrimeSpectrum.comap_basicOpen f.hom z

/-- The image of a chart in a glued scheme intersects a second chart
precisely in the range of their specified overlap map. -/
theorem glue_chart_membership (D : Scheme.GlueData.{uGlue}) (i j : D.J)
    (y : D.U j) :
    D.ι j y ∈ Set.range (D.ι i) ↔ y ∈ Set.range (D.f j i) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨z,hz,_⟩ := (D.ι_eq_iff j i y x).1 hx.symm
    exact ⟨z,hz⟩
  · rintro ⟨z,rfl⟩
    refine ⟨(D.t j i ≫ D.f i j) z,?_⟩
    exact ((D.ι_eq_iff j i _ _).2 ⟨z,rfl,rfl⟩).symm

/-- The chart inverse-image equality follows from the actual overlap
inverse-image equalities and the joint surjectivity of the charts. -/
theorem glued_chart_preimage_of_overlap (D E : Scheme.GlueData.{uGlue})
    (e : D.J ≃ E.J) (F : D.glued ⟶ E.glued)
    (m : ∀ a : D.J, D.U a ⟶ E.U (e a))
    (hm : ∀ a, D.ι a ≫ F = m a ≫ E.ι (e a))
    (hpre : ∀ j i : D.J, j ≠ i → ∀ y : D.U j,
      m j y ∈ Set.range (E.f (e j) (e i)) ↔ y ∈ Set.range (D.f j i))
    (i : D.J) :
    F ⁻¹ᵁ (E.ι (e i)).opensRange = (D.ι i).opensRange := by
  ext x
  change F x ∈ Set.range (E.ι (e i)) ↔ x ∈ Set.range (D.ι i)
  obtain ⟨j,y,rfl⟩ := D.ι_jointly_surjective x
  have he : F (D.ι j y) = E.ι (e j) (m j y) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun k : D.U j ⟶ E.glued => k y) (hm j)
  rw [he]
  by_cases hj : j = i
  · subst j
    constructor
    · intro _
      exact ⟨y,rfl⟩
    · intro _
      exact ⟨m i y,rfl⟩
  · rw [glue_chart_membership E (e i) (e j),
      glue_chart_membership D i j]
    exact hpre j i hj y

/-- The corresponding chart squares are Cartesian, by the actual
open-immersion criterion. This does not assume a global finite map. -/
theorem glued_chart_isPullback (D E : Scheme.GlueData.{uGlue})
    (e : D.J ≃ E.J) (F : D.glued ⟶ E.glued)
    (m : ∀ a : D.J, D.U a ⟶ E.U (e a))
    (hm : ∀ a, D.ι a ≫ F = m a ≫ E.ι (e a))
    (hpre : ∀ j i : D.J, j ≠ i → ∀ y : D.U j,
      m j y ∈ Set.range (E.f (e j) (e i)) ↔ y ∈ Set.range (D.f j i))
    (i : D.J) : IsPullback (m i) (D.ι i) (E.ι (e i)) F :=
  IsOpenImmersion.isPullback (m i) (D.ι i) (E.ι (e i)) F (hm i)
    (glued_chart_preimage_of_overlap D E e F m hm hpre i)

set_option backward.isDefEq.respectTransparency false in
/-- Finiteness descends from the Cartesian chart squares, rather than
from a source cover alone. -/
theorem glued_map_finite_of_cartesian_charts (D E : Scheme.GlueData.{uGlue})
    (e : D.J ≃ E.J) (F : D.glued ⟶ E.glued)
    (m : ∀ a : D.J, D.U a ⟶ E.U (e a))
    (hp : ∀ i, IsPullback (D.ι i) (m i) F (E.ι (e i)))
    (hf : ∀ i, IsFinite (m i)) : IsFinite F := by
  letI : HasAffineProperty (@IsFinite.{uGlue})
      (fun X _ f _ => IsAffine X ∧ RingHom.Finite (f.appTop).hom) :=
    inferInstance
  letI : IsZariskiLocalAtTarget (@IsFinite.{uGlue}) := inferInstance
  refine (IsZariskiLocalAtTarget.iff_of_openCover
    (P := @IsFinite.{uGlue}) E.openCover).2 ?_
  intro a
  obtain ⟨i,rfl⟩ := e.surjective a
  change IsFinite (pullback.snd F (E.ι (e i)))
  rw [← (hp i).isoPullback_inv_snd]
  exact MorphismProperty.RespectsIso.precomp (@IsFinite.{uGlue})
    (hp i).isoPullback.inv (m i) (hf i)

variable (L : Type*) [Field L] (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

set_option maxHeartbeats 2000000 in
theorem glued_double_cover_left :
    (quotientCurveGlueData L N g xi hd).ι (ULift.up false) ≫
        gluedDoubleCoverMap L N g xi hd =
      affineCoverMap L N xi ≫ (projectiveLineGlueData L).ι (ULift.up false) := by
  unfold gluedDoubleCoverMap
  apply twoOpenGlueMap_left

set_option maxHeartbeats 2000000 in
theorem glued_double_cover_right :
    (quotientCurveGlueData L N g xi hd).ι (ULift.up true) ≫
        gluedDoubleCoverMap L N g xi hd =
      infinityCoverMap L N xi ≫ (projectiveLineGlueData L).ι (ULift.up true) := by
  unfold gluedDoubleCoverMap
  apply twoOpenGlueMap_right

theorem affine_cover_overlap_preimage :
    (affineCoverMap L N xi) ⁻¹ᵁ (baseOverlapInclusion L).opensRange =
      (affineOverlapInclusion L N xi).opensRange := by
  exact localization_chart_preimage
    (CommRingCat.ofHom (algebraMap (Polynomial L) (affineCoordinateRing L N xi))) X

theorem infinity_cover_overlap_preimage :
    (infinityCoverMap L N xi) ⁻¹ᵁ (baseOverlapInclusionInfinity L).opensRange =
      (commonOverlapInfinity L N g xi hd).opensRange := by
  unfold baseOverlapInclusionInfinity commonOverlapInfinity
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso]
  exact localization_chart_preimage
    (CommRingCat.ofHom (algebraMap (Polynomial L) (infinityCoordinateRing L N xi))) X

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_double_cover_left
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_double_cover_right
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_cover_overlap_preimage
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_cover_overlap_preimage
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_chart_isPullback
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_map_finite_of_cartesian_charts

/-! Specialize the verified two-chart pullback construction to the actual
Dickson double cover. All preimage conditions are discharged by the
localization identities on the specific coordinate rings. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe uGlue

theorem scheme_range_iso_precomp {X Y Z : Scheme.{uGlue}}
    (e : X ≅ Y) (f : Y ⟶ Z) :
    Set.range (e.hom ≫ f) = Set.range f := by
  ext z
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨e.hom x,(Scheme.Hom.comp_apply e.hom f x).symm.trans hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := e.hom.homeomorph.surjective y
    refine ⟨x,?_⟩
    exact (Scheme.Hom.comp_apply e.hom f x).trans
      ((congrArg (fun w : Y => f w) hx).trans hy)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Off-diagonal overlap maps of GlueData and GlueData' have identical
ranges, since the additional source transport is an isomorphism. -/
theorem glueData'_overlap_range (D' : CategoryTheory.GlueData' Scheme.{uGlue})
    (a b : D'.J) (hab : a ≠ b) :
    Set.range ((CategoryTheory.GlueData.ofGlueData' D').f a b) =
      Set.range (D'.f a b hab) := by
  classical
  let D := CategoryTheory.GlueData.ofGlueData' D'
  let e : D.V (a,b) ≅ D'.V a b hab :=
    eqToIso (by exact dite_eq_right hab)
  have hf : D.f a b = e.hom ≫ D'.f a b hab := by
    simp only [D,e,CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f',dite_eq_right hab,eqToIso.hom]
  change Set.range (D.f a b) = _
  calc
    Set.range (D.f a b) = Set.range (e.hom ≫ D'.f a b hab) :=
      congrArg (fun k : D.V (a,b) ⟶ D.U a => Set.range k) hf
    _ = Set.range (D'.f a b hab) := scheme_range_iso_precomp e (D'.f a b hab)

theorem overlap_membership_of_preimage {X Y O P : Scheme.{uGlue}}
    (f : X ⟶ Y) (i : O ⟶ X) (j : P ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (h : f ⁻¹ᵁ j.opensRange = i.opensRange) (x : X) :
    f x ∈ Set.range j ↔ x ∈ Set.range i := by
  have he := congrArg (fun U : X.Opens => x ∈ U) h
  exact Iff.of_eq he

variable (L : Type*) [Field L] (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

local notation "D" => quotientCurveGlueData L N g xi hd
local notation "E" => projectiveLineGlueData L

def doubleCoverChartIndex : (D).J ≃ (E).J :=
  Equiv.refl _

def doubleCoverChartMap (a : (D).J) :
    (D).U a ⟶ (E).U (doubleCoverChartIndex L N g xi hd a) := by
  rcases a with ⟨b⟩
  cases b
  · exact affineCoverMap L N xi
  · exact infinityCoverMap L N xi

theorem double_cover_chart_commutes (a : (D).J) :
    (D).ι a ≫ gluedDoubleCoverMap L N g xi hd =
      doubleCoverChartMap L N g xi hd a ≫ (E).ι (doubleCoverChartIndex L N g xi hd a) := by
  rcases a with ⟨b⟩
  cases b
  · exact glued_double_cover_left L N g xi hd
  · exact glued_double_cover_right L N g xi hd

theorem double_cover_chart_finite (a : (D).J) :
    IsFinite (doubleCoverChartMap L N g xi hd a) := by
  rcases a with ⟨b⟩
  cases b
  · exact affine_cover_map_finite L N xi
  · exact infinity_cover_map_finite L N xi

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem double_cover_overlap_membership (a b : (D).J) (hab : a ≠ b) (x : (D).U a) :
    doubleCoverChartMap L N g xi hd a x ∈
      Set.range ((E).f (doubleCoverChartIndex L N g xi hd a)
        (doubleCoverChartIndex L N g xi hd b)) ↔ x ∈ Set.range ((D).f a b) := by
  have hn : doubleCoverChartIndex L N g xi hd a ≠
      doubleCoverChartIndex L N g xi hd b :=
    fun h => hab ((doubleCoverChartIndex L N g xi hd).injective h)
  have hrE : Set.range ((E).f (doubleCoverChartIndex L N g xi hd a)
        (doubleCoverChartIndex L N g xi hd b)) =
      Set.range ((twoOpenGlueData' (baseOverlapInclusion L)
        (baseOverlapInclusionInfinity L)).f _ _ hn) :=
    glueData'_overlap_range (twoOpenGlueData' (baseOverlapInclusion L)
      (baseOverlapInclusionInfinity L)) _ _ hn
  have hrD : Set.range ((D).f a b) =
      Set.range ((twoOpenGlueData' (affineOverlapInclusion L N xi)
        (commonOverlapInfinity L N g xi hd)).f a b hab) :=
    glueData'_overlap_range (twoOpenGlueData' (affineOverlapInclusion L N xi)
      (commonOverlapInfinity L N g xi hd)) a b hab
  rw [hrE,hrD]
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  cases a <;> cases b
  · exact (hab rfl).elim
  · exact overlap_membership_of_preimage (affineCoverMap L N xi)
      (affineOverlapInclusion L N xi) (baseOverlapInclusion L)
      (affine_cover_overlap_preimage L N xi) x
  · exact overlap_membership_of_preimage (infinityCoverMap L N xi)
      (commonOverlapInfinity L N g xi hd) (baseOverlapInclusionInfinity L)
      (infinity_cover_overlap_preimage L N g xi hd) x
  · exact (hab rfl).elim

theorem double_cover_cartesian_chart (a : (D).J) :
    IsPullback (doubleCoverChartMap L N g xi hd a) ((D).ι a)
      ((E).ι (doubleCoverChartIndex L N g xi hd a)) (gluedDoubleCoverMap L N g xi hd) :=
  glued_chart_isPullback D E (doubleCoverChartIndex L N g xi hd)
    (gluedDoubleCoverMap L N g xi hd) (doubleCoverChartMap L N g xi hd)
    (double_cover_chart_commutes L N g xi hd)
    (double_cover_overlap_membership L N g xi hd) a

theorem glued_double_cover_finite :
    IsFinite (gluedDoubleCoverMap L N g xi hd) :=
  glued_map_finite_of_cartesian_charts D E (doubleCoverChartIndex L N g xi hd)
    (gluedDoubleCoverMap L N g xi hd) (doubleCoverChartMap L N g xi hd)
    (fun a => (double_cover_cartesian_chart L N g xi hd a).flip)
    (double_cover_chart_finite L N g xi hd)

/-- Relative properness over the glued base follows from finiteness.
Absolute properness over L still requires the base projective-line
identification and structural morphism. -/
theorem glued_double_cover_proper :
    IsProper (gluedDoubleCoverMap L N g xi hd) := by
  letI : IsFinite (gluedDoubleCoverMap L N g xi hd) :=
    glued_double_cover_finite L N g xi hd
  infer_instance

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.double_cover_cartesian_chart
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_double_cover_finite
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_double_cover_proper

/-! Ground-field structural morphisms and infinitesimal smoothness of
the actual hyperelliptic coordinate rings. No properness of the base
or identification of sheaf cohomology is assumed without stating it. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

variable (L : Type*) [Field L]

def baseAffineStructure :
    Spec (CommRingCat.of (Polynomial L)) ⟶ Spec (CommRingCat.of L) :=
  Spec.map (CommRingCat.ofHom (C : L →+* Polynomial L))

theorem base_overlap_structure_compat :
    baseOverlapInclusion L ≫ baseAffineStructure L =
      baseOverlapInclusionInfinity L ≫ baseAffineStructure L := by
  have hr : baseLaurentCoeff L =
      (baseLaurentInversion L).comp (baseLaurentCoeff L) := by
    ext c
    exact (baseLaurentInversion_coeff L c).symm
  have hs := congrArg (fun k : L →+* baseLaurentRing L =>
    Spec.map (CommRingCat.ofHom k)) hr
  change Spec.map (CommRingCat.ofHom (algebraMap (Polynomial L) (baseLaurentRing L))) ≫
      Spec.map (CommRingCat.ofHom (C : L →+* Polynomial L)) =
    (Spec.map (CommRingCat.ofHom (baseLaurentInversion L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial L) (baseLaurentRing L)))) ≫
      Spec.map (CommRingCat.ofHom (C : L →+* Polynomial L))
  simpa only [baseLaurentCoeff, RingHom.comp_assoc, CommRingCat.ofHom_comp,
    Spec.map_comp, Category.assoc] using hs

def gluedBaseStructure : gluedProjectiveLine L ⟶ Spec (CommRingCat.of L) :=
  twoOpenGlueMap (baseOverlapInclusion L) (baseOverlapInclusionInfinity L)
    (baseAffineStructure L) (baseAffineStructure L) (base_overlap_structure_compat L)

variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

def gluedCurveStructure : gluedQuotientCurve L N g xi hd ⟶ Spec (CommRingCat.of L) :=
  gluedDoubleCoverMap L N g xi hd ≫ gluedBaseStructure L

/-- The remaining absolute properness obligation is exactly properness
of the base structural morphism (to be proved by identifying it with P^1). -/
theorem glued_curve_proper_of_base_proper (hb : IsProper (gluedBaseStructure L)) :
    IsProper (gluedCurveStructure L N g xi hd) := by
  letI : IsProper (gluedBaseStructure L) := hb
  letI : IsProper (gluedDoubleCoverMap L N g xi hd) :=
    glued_double_cover_proper L N g xi hd
  unfold gluedCurveStructure
  infer_instance

end

section InfinitesimalSmoothness
variable {L S : Type*} [Field L] [CharZero L] [CommRing S] [Algebra L S]

/-- Explicit square-zero correction for y^2 = F(x). The Bezout identity
for F,F' supplies coefficients for both coordinate corrections, so this
works over arbitrary test algebras, not only field-valued points. -/
theorem hyperelliptic_square_zero_lift (F : Polynomial L) (hF : F.Separable)
    (I : Ideal S) (hI : I^2 = ⊥) (x y : S)
    (heI : y^2 - Polynomial.aeval x F ∈ I) :
    ∃ x' y' : S, x'-x ∈ I ∧ y'-y ∈ I ∧ y'^2 = Polynomial.aeval x' F := by
  obtain ⟨a,b,hab⟩ := hF
  let c : S := Polynomial.aeval x a
  let d : S := Polynomial.aeval x b
  let e : S := y^2 - Polynomial.aeval x F
  let k : S := algebraMap L S ((2 : L)⁻¹)
  have hk : 2*k = 1 := by
    change (2 : S) * algebraMap L S ((2 : L)⁻¹) = 1
    rw [← map_ofNat (algebraMap L S) 2, ← map_mul]
    simp
  have hbez : c * Polynomial.aeval x F + d * Polynomial.aeval x F.derivative = 1 := by
    have h := congrArg (fun p : Polynomial L => Polynomial.aeval x p) hab
    simpa only [map_add,map_mul,map_one,c,d] using h
  have he : e^2 = 0 := by
    have h : e^2 ∈ I^2 := Ideal.pow_mem_pow heI 2
    rw [hI] at h
    exact Ideal.mem_bot.mp h
  let dx : S := d*e
  let dy : S := -(k*c*y*e)
  have hdx : dx^2 = 0 := by
    calc
      dx^2 = d^2*e^2 := by dsimp [dx]; ring
      _ = 0 := by rw [he,mul_zero]
  have hdy : dy^2 = 0 := by
    calc
      dy^2 = (k*c*y)^2*e^2 := by dsimp [dy]; ring
      _ = 0 := by rw [he,mul_zero]
  refine ⟨x+dx,y+dy,?_,?_,?_⟩
  · rw [add_sub_cancel_left]
    exact I.mul_mem_left d heI
  · rw [add_sub_cancel_left]
    exact I.neg_mem (I.mul_mem_left (k*c*y) heI)
  · rw [Polynomial.aeval_add_of_sq_eq_zero F x dx hdx]
    calc
      (y+dy)^2 = y^2+2*y*dy := by linear_combination hdy
      _ = y^2-c*y^2*e := by
        dsimp [dy]
        linear_combination (-c*y^2*e)*hk
      _ = Polynomial.aeval x F + Polynomial.aeval x F.derivative*dx := by
        dsimp [dx,e] at *
        linear_combination -(y^2-Polynomial.aeval x F)*hbez-c*he

end InfinitesimalSmoothness

section CoordinateAlgebraSmoothness
variable {L : Type*} [Field L] [CharZero L]

noncomputable abbrev hyperellipticEquation (F : Polynomial L) : Polynomial (Polynomial L) :=
  X^2 - C F

theorem hyperelliptic_adjoinRoot_relation (F : Polynomial L) :
    (AdjoinRoot.root (hyperellipticEquation F))^2 =
      Polynomial.aeval (AdjoinRoot.of (hyperellipticEquation F) X) F := by
  have h := AdjoinRoot.eval₂_root (hyperellipticEquation F)
  change (X^2 - C F : Polynomial (Polynomial L)).eval₂
    (AdjoinRoot.of (hyperellipticEquation F)) (AdjoinRoot.root (hyperellipticEquation F)) = 0 at h
  simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  have he := Polynomial.aeval_algHom_apply (AdjoinRoot.ofAlgHom L (hyperellipticEquation F))
    (X : Polynomial L) F
  rw [Polynomial.aeval_X_left_apply] at he
  exact (sub_eq_zero.mp h).trans he.symm

set_option maxHeartbeats 3000000 in
theorem hyperelliptic_coordinate_formallySmooth (F : Polynomial L) (hF : F.Separable) :
    Algebra.FormallySmooth L (AdjoinRoot (hyperellipticEquation F)) := by
  classical
  let P := hyperellipticEquation F
  apply Algebra.FormallySmooth.of_comp_surjective
  intro S _ _ I hI f
  let q := Ideal.Quotient.mkₐ L I
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (f (AdjoinRoot.of P X))
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (f (AdjoinRoot.root P))
  change q x = f (AdjoinRoot.of P X) at hx
  change q y = f (AdjoinRoot.root P) at hy
  have hq : q (y^2-Polynomial.aeval x F) = 0 := by
    rw [map_sub,map_pow,hy,← Polynomial.aeval_algHom_apply q x F,hx,
      Polynomial.aeval_algHom_apply f (AdjoinRoot.of P X) F,
      ← map_pow,hyperelliptic_adjoinRoot_relation F,sub_self]
  have heI : y^2-Polynomial.aeval x F ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp hq
  obtain ⟨x',y',hxI,hyI,heq⟩ := hyperelliptic_square_zero_lift F hF I hI x y heI
  have hx' : q x' = f (AdjoinRoot.of P X) := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hxI
    change q (x'-x) = 0 at h
    rw [map_sub,sub_eq_zero,hx] at h
    exact h
  have hy' : q y' = f (AdjoinRoot.root P) := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hyI
    change q (y'-y) = 0 at h
    rw [map_sub,sub_eq_zero,hy] at h
    exact h
  have hroot : P.eval₂ (↑(Polynomial.aeval x' : Polynomial L →ₐ[L] S) : Polynomial L →+* S) y' = 0 := by
    change (X^2-C F : Polynomial (Polynomial L)).eval₂
      (Polynomial.aeval x' : Polynomial L →ₐ[L] S).toRingHom y' = 0
    simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C]
    exact sub_eq_zero.mpr heq
  refine ⟨AdjoinRoot.liftAlgHom P (Polynomial.aeval x') y' hroot,?_⟩
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro r
      change q (AdjoinRoot.liftAlgHom P (Polynomial.aeval x') y' hroot
        (AdjoinRoot.of P (C r))) = f (AdjoinRoot.of P (C r))
      rw [AdjoinRoot.liftAlgHom_of,Polynomial.aeval_C]
      exact (q.commutes r).trans (f.commutes r).symm
    · change q (AdjoinRoot.liftAlgHom P (Polynomial.aeval x') y' hroot
        (AdjoinRoot.of P X)) = f (AdjoinRoot.of P X)
      rw [AdjoinRoot.liftAlgHom_of,Polynomial.aeval_X]
      exact hx'
  · change q (AdjoinRoot.liftAlgHom P (Polynomial.aeval x') y' hroot
      (AdjoinRoot.root P)) = f (AdjoinRoot.root P)
    rw [AdjoinRoot.liftAlgHom_root]
    exact hy'

theorem hyperelliptic_coordinate_smooth (F : Polynomial L) (hF : F.Separable) :
    Algebra.Smooth L (AdjoinRoot (hyperellipticEquation F)) where
  formallySmooth := hyperelliptic_coordinate_formallySmooth F hF
  finitePresentation := inferInstance

theorem affine_coordinate_smooth (N : ℕ) (xi : ℚ)
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    Algebra.Smooth L (affineCoordinateRing L N xi) :=
  hyperelliptic_coordinate_smooth _ hsep

theorem infinity_coordinate_smooth_of_separable (N : ℕ) (xi : ℚ)
    (hsep : (infinityBranch (L := L) N xi).Separable) :
    Algebra.Smooth L (infinityCoordinateRing L N xi) :=
  hyperelliptic_coordinate_smooth _ hsep

theorem affine_chart_smooth (N : ℕ) (xi : ℚ)
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    Smooth (affineCoverMap L N xi ≫ baseAffineStructure L) := by
  unfold affineCoverMap baseAffineStructure
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (affine_coordinate_smooth N xi hsep)

theorem infinity_chart_smooth_of_separable (N : ℕ) (xi : ℚ)
    (hsep : (infinityBranch (L := L) N xi).Separable) :
    Smooth (infinityCoverMap L N xi ≫ baseAffineStructure L) := by
  unfold infinityCoverMap baseAffineStructure
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (infinity_coordinate_smooth_of_separable N xi hsep)

end CoordinateAlgebraSmoothness
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.gluedCurveStructure
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_curve_proper_of_base_proper
#print axioms PaperIIClean.Manuscript.ToricGeometry.hyperelliptic_square_zero_lift
#print axioms PaperIIClean.Manuscript.ToricGeometry.hyperelliptic_coordinate_formallySmooth
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_chart_smooth
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_chart_smooth_of_separable

/-! Further geometric development. The reflection proof handles zero
roots of F as well: the reversed polynomial has nonzero constant
coefficient, and a squared factor of it reflects to a squared factor
of F. The Laurent comparison is with the actual overlap ring.
Neither a cohomology comparison nor an application of DDMM is asserted
merely from the numerical genus calculation. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

section ReverseSeparable
variable {L : Type*} [Field L] [CharZero L]

theorem polynomial_reverse_separable (F : Polynomial L) (hF : F.Separable) :
    F.reverse.Separable := by
  apply PerfectField.separable_iff_squarefree.mpr
  intro q hq
  obtain ⟨r,hr⟩ := hq
  have hrev : F.reverse ≠ 0 := fun h => hF.ne_zero (Polynomial.reverse_eq_zero.mp h)
  have hqne : q ≠ 0 := by
    intro h
    apply hrev
    simpa [h] using hr
  have hrne : r ≠ 0 := by
    intro h
    apply hrev
    simpa [h] using hr
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h0
    have hqeval : q.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero,h0]
    have he := congrArg (fun p : Polynomial L => p.eval 0) hr
    have hF0 : F.reverse.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse]
      exact Polynomial.leadingCoeff_ne_zero.mpr hF.ne_zero
    apply hF0
    simpa only [Polynomial.eval_mul,hqeval,zero_mul] using he
  have hd : F.reverse.natDegree = q.natDegree+q.natDegree+r.natDegree := by
    rw [hr,Polynomial.natDegree_mul' (mul_ne_zero
      (Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hqne hqne))
      (Polynomial.leadingCoeff_ne_zero.mpr hrne)),
      Polynomial.natDegree_mul' (mul_ne_zero
        (Polynomial.leadingCoeff_ne_zero.mpr hqne)
        (Polynomial.leadingCoeff_ne_zero.mpr hqne))]
  let n := F.natDegree - (q.natDegree+q.natDegree)
  have hn : r.natDegree ≤ n := by
    have hle := F.reverse_natDegree_le
    dsimp [n]
    omega
  have hsum : q.natDegree+q.natDegree+n = F.natDegree := by
    have hle := F.reverse_natDegree_le
    dsimp [n]
    omega
  have hqq : (q*q).natDegree = q.natDegree+q.natDegree :=
    Polynomial.natDegree_mul' (mul_ne_zero
      (Polynomial.leadingCoeff_ne_zero.mpr hqne)
      (Polynomial.leadingCoeff_ne_zero.mpr hqne))
  have hfac : F = q.reverse*q.reverse*(r.reflect n) := by
    calc
      F = F.reverse.reflect F.natDegree := by simp [Polynomial.reverse]
      _ = ((q*q)*r).reflect (q.natDegree+q.natDegree+n) := by rw [hr,hsum]
      _ = (q*q).reflect (q.natDegree+q.natDegree) * r.reflect n :=
        Polynomial.reflect_mul (q*q) r hqq.le hn
      _ = q.reverse*q.reverse*r.reflect n := by
        rw [Polynomial.reflect_mul q q le_rfl le_rfl]
        rfl
  have hu : IsUnit q.reverse := hF.squarefree q.reverse ⟨r.reflect n,hfac⟩
  have htr : q.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hq0)
  have hqr : q.reverse.natDegree = q.natDegree := by
    rw [Polynomial.reverse_natDegree,htr,Nat.sub_zero]
  apply Polynomial.isUnit_iff_degree_eq_zero.mpr
  have hd0 := Polynomial.isUnit_iff_degree_eq_zero.mp hu
  rw [Polynomial.degree_eq_natDegree (fun h => hqne (Polynomial.reverse_eq_zero.mp h)),
    hqr] at hd0
  rw [Polynomial.degree_eq_natDegree hqne]
  exact hd0

theorem infinity_coordinate_smooth (N : ℕ) (xi : ℚ)
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    Algebra.Smooth L (infinityCoordinateRing L N xi) :=
  infinity_coordinate_smooth_of_separable N xi (polynomial_reverse_separable _ hsep)

theorem infinity_chart_smooth (N : ℕ) (xi : ℚ)
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    Smooth (infinityCoverMap L N xi ≫ baseAffineStructure L) :=
  infinity_chart_smooth_of_separable N xi (polynomial_reverse_separable _ hsep)

end ReverseSeparable

section StructuralRestrictions
variable (L : Type*) [Field L] (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

theorem glued_base_structure_left :
    (projectiveLineGlueData L).ι (ULift.up false) ≫ gluedBaseStructure L =
      baseAffineStructure L := by
  unfold gluedBaseStructure
  apply twoOpenGlueMap_left

theorem glued_base_structure_right :
    (projectiveLineGlueData L).ι (ULift.up true) ≫ gluedBaseStructure L =
      baseAffineStructure L := by
  unfold gluedBaseStructure
  apply twoOpenGlueMap_right

set_option backward.isDefEq.respectTransparency false in
theorem glued_curve_structure_left :
    (quotientCurveGlueData L N g xi hd).ι (ULift.up false) ≫
        gluedCurveStructure L N g xi hd =
      affineCoverMap L N xi ≫ baseAffineStructure L := by
  let j := (quotientCurveGlueData L N g xi hd).ι (ULift.up false)
  let i := (projectiveLineGlueData L).ι (ULift.up false)
  let F := gluedDoubleCoverMap L N g xi hd
  let S := gluedBaseStructure L
  let m := affineCoverMap L N xi
  have h₁ : j ≫ F = m ≫ i := glued_double_cover_left L N g xi hd
  have h₂ : i ≫ S = baseAffineStructure L := glued_base_structure_left L
  change j ≫ (F ≫ S) = m ≫ baseAffineStructure L
  calc
    j ≫ (F ≫ S) = (j ≫ F) ≫ S := (Category.assoc _ _ _).symm
    _ = (m ≫ i) ≫ S := congrArg (fun k => k ≫ S) h₁
    _ = m ≫ (i ≫ S) := Category.assoc _ _ _
    _ = m ≫ baseAffineStructure L := congrArg (fun k => m ≫ k) h₂

set_option backward.isDefEq.respectTransparency false in
theorem glued_curve_structure_right :
    (quotientCurveGlueData L N g xi hd).ι (ULift.up true) ≫
        gluedCurveStructure L N g xi hd =
      infinityCoverMap L N xi ≫ baseAffineStructure L := by
  let j := (quotientCurveGlueData L N g xi hd).ι (ULift.up true)
  let i := (projectiveLineGlueData L).ι (ULift.up true)
  let F := gluedDoubleCoverMap L N g xi hd
  let S := gluedBaseStructure L
  let m := infinityCoverMap L N xi
  have h₁ : j ≫ F = m ≫ i := glued_double_cover_right L N g xi hd
  have h₂ : i ≫ S = baseAffineStructure L := glued_base_structure_right L
  change j ≫ (F ≫ S) = m ≫ baseAffineStructure L
  calc
    j ≫ (F ≫ S) = (j ≫ F) ≫ S := (Category.assoc _ _ _).symm
    _ = (m ≫ i) ≫ S := congrArg (fun k => k ≫ S) h₁
    _ = m ≫ (i ≫ S) := Category.assoc _ _ _
    _ = m ≫ baseAffineStructure L := congrArg (fun k => m ≫ k) h₂

set_option backward.isDefEq.respectTransparency false in
theorem glued_curve_smooth [CharZero L]
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    Smooth (gluedCurveStructure L N g xi hd) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth)
    (quotientCurveGlueData L N g xi hd).openCover
  rintro ⟨b⟩
  cases b
  · change Smooth ((quotientCurveGlueData L N g xi hd).ι (ULift.up false) ≫
      gluedCurveStructure L N g xi hd)
    rw [glued_curve_structure_left]
    exact affine_chart_smooth N xi hsep
  · change Smooth ((quotientCurveGlueData L N g xi hd).ι (ULift.up true) ≫
      gluedCurveStructure L N g xi hd)
    rw [glued_curve_structure_right]
    exact infinity_chart_smooth N xi hsep

/-- Transfer properness across a comparison isomorphism over the field.
This is a criterion, not a construction of the projective-line isomorphism. -/
theorem glued_base_proper_of_comparison {X : Scheme}
    (e : gluedProjectiveLine L ≅ X) (f : X ⟶ Spec (CommRingCat.of L))
    (he : gluedBaseStructure L = e.hom ≫ f) (hf : IsProper f) :
    IsProper (gluedBaseStructure L) := by
  rw [he]
  letI : IsProper f := hf
  infer_instance

end StructuralRestrictions

section LaurentComparison
variable (L : Type*) [Field L]

/-- The base overlap used by the glued curve is the genuine Laurent
polynomial algebra, whose additive coefficients are finitely supported
on the integers. -/
def baseLaurentComparison :
    baseLaurentRing L ≃ₐ[Polynomial L] LaurentPolynomial L :=
  IsLocalization.algEquiv (Submonoid.powers (X : Polynomial L))
    (baseLaurentRing L) (LaurentPolynomial L)

theorem base_laurent_comparison_polynomial (f : Polynomial L) :
    baseLaurentComparison L (algebraMap (Polynomial L) (baseLaurentRing L) f) =
      Polynomial.toLaurent f := by
  rw [(baseLaurentComparison L).commutes,LaurentPolynomial.algebraMap_eq_toLaurent]

theorem base_laurent_comparison_coordinate :
    baseLaurentComparison L (baseLaurentUnit L : baseLaurentRing L) =
      LaurentPolynomial.T 1 := by
  change baseLaurentComparison L (algebraMap (Polynomial L) (baseLaurentRing L) X) = _
  rw [base_laurent_comparison_polynomial,Polynomial.toLaurent_X]

theorem base_laurent_comparison_constant (c : L) :
    baseLaurentComparison L (baseLaurentCoeff L c) = LaurentPolynomial.C c := by
  change baseLaurentComparison L (algebraMap (Polynomial L) (baseLaurentRing L) (C c)) = _
  rw [base_laurent_comparison_polynomial,Polynomial.toLaurent_C]

end LaurentComparison
end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.polynomial_reverse_separable
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_curve_smooth
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_base_proper_of_comparison
#print axioms PaperIIClean.Manuscript.ToricGeometry.baseLaurentComparison
#print axioms PaperIIClean.Manuscript.ToricGeometry.base_laurent_comparison_coordinate

/-! Valuative criterion for the actual glued projective line.
The chart points below are scheme morphisms, not just scalar points.
The reciprocal switch is proved using the actual localization and
the gluing relation. This is the existence half of properness;
uniqueness and the finiteness conditions must also be established. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

universe uPoint
variable (L : Type uPoint) [Field L]

def baseChartInclusion (b : Bool) :
    Spec (CommRingCat.of (Polynomial L)) ⟶ gluedProjectiveLine L := by
  cases b
  · exact (projectiveLineGlueData L).ι (ULift.up false)
  · exact (projectiveLineGlueData L).ι (ULift.up true)

set_option backward.isDefEq.respectTransparency false in
instance baseChartInclusion_open (b : Bool) :
    IsOpenImmersion (baseChartInclusion L b) := by
  cases b
  · exact (projectiveLineGlueData L).ι_isOpenImmersion (ULift.up false)
  · exact (projectiveLineGlueData L).ι_isOpenImmersion (ULift.up true)

theorem base_chart_jointly_surjective (z : gluedProjectiveLine L) :
    ∃ (b : Bool) (w : Spec (CommRingCat.of (Polynomial L))),
      baseChartInclusion L b w = z := by
  obtain ⟨b,w,hw⟩ := (projectiveLineGlueData L).ι_jointly_surjective z
  rcases b with ⟨b⟩
  cases b
  · exact ⟨false,w,hw⟩
  · exact ⟨true,w,hw⟩

theorem base_chart_structure (b : Bool) :
    baseChartInclusion L b ≫ gluedBaseStructure L = baseAffineStructure L := by
  cases b
  · exact glued_base_structure_left L
  · exact glued_base_structure_right L

theorem base_chart_glue :
    baseOverlapInclusion L ≫ baseChartInclusion L false =
      baseOverlapInclusionInfinity L ≫ baseChartInclusion L true :=
  twoOpenGlue_condition (baseOverlapInclusion L) (baseOverlapInclusionInfinity L)

variable {L}
variable {R S : Type uPoint} [CommRing R] [CommRing S]

def baseChartPoint (b : Bool) (c : L →+* R) (x : R) :
    Spec (CommRingCat.of R) ⟶ gluedProjectiveLine L :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c x)) ≫ baseChartInclusion L b

theorem base_chart_point_structure (b : Bool) (c : L →+* R) (x : R) :
    baseChartPoint b c x ≫ gluedBaseStructure L = Spec.map (CommRingCat.ofHom c) := by
  unfold baseChartPoint
  rw [Category.assoc,base_chart_structure]
  have h : (Polynomial.eval₂RingHom c x).comp C = c := by
    ext a
    simp
  have hh := congrArg (fun k : L →+* R => Spec.map (CommRingCat.ofHom k)) h
  simpa only [baseAffineStructure,CommRingCat.ofHom_comp,Spec.map_comp] using hh

theorem base_chart_point_functorial (f : R →+* S) (b : Bool) (c : L →+* R) (x : R) :
    Spec.map (CommRingCat.ofHom f) ≫ baseChartPoint b c x =
      baseChartPoint b (f.comp c) (f x) := by
  have h : f.comp (Polynomial.eval₂RingHom c x) =
      Polynomial.eval₂RingHom (f.comp c) (f x) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp
  have hh := congrArg (fun k : Polynomial L →+* S =>
    Spec.map (CommRingCat.ofHom k) ≫ baseChartInclusion L b) h
  simpa only [baseChartPoint,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc] using hh

set_option backward.isDefEq.respectTransparency false in
/-- Every field-valued point is represented in one of the two actual
affine charts, with its coefficient map and affine coordinate. -/
theorem base_chart_point_representation {K : Type uPoint} [Field K]
    (f : Spec (CommRingCat.of K) ⟶ gluedProjectiveLine L) :
    ∃ (b : Bool) (c : L →+* K) (x : K), baseChartPoint b c x = f := by
  obtain ⟨b,w,hw⟩ := base_chart_jointly_surjective L (f (default : PrimeSpectrum K))
  have h : Set.range f ⊆ Set.range (baseChartInclusion L b) := by
    rintro z ⟨v,rfl⟩
    have hv : v = (default : PrimeSpectrum K) := Subsingleton.elim _ _
    exact ⟨w,hw.trans (congrArg (fun t : PrimeSpectrum K => f t) hv).symm⟩
  let l := IsOpenImmersion.lift (baseChartInclusion L b) f h
  obtain ⟨φ,hφ : Spec.map φ = l⟩ := Spec.homEquiv.symm.surjective l
  let c : L →+* K := φ.hom.comp C
  have he : Polynomial.eval₂RingHom c (φ.hom X) = φ.hom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [c]
    · simp
  refine ⟨b,c,φ.hom X,?_⟩
  unfold baseChartPoint
  rw [he]
  change Spec.map φ ≫ baseChartInclusion L b = f
  rw [hφ]
  exact IsOpenImmersion.lift_fac _ _ h

set_option backward.isDefEq.respectTransparency false in
/-- Reciprocal coordinates determine the same point on the actual
glued projective line, over every commutative test ring. -/
theorem base_chart_point_switch (c : L →+* R) (u : Rˣ) :
    baseChartPoint false c (u : R) = baseChartPoint true c (↑u⁻¹ : R) := by
  let φ := Polynomial.eval₂RingHom c (u : R)
  have hu : IsUnit (φ X) := by simpa [φ] using u.isUnit
  let k : baseLaurentRing L →+* R := IsLocalization.Away.lift (X : Polynomial L) (g := φ) hu
  have hk : k.comp (algebraMap (Polynomial L) (baseLaurentRing L)) = φ :=
    IsLocalization.Away.lift_comp (X : Polynomial L) (g := φ) hu
  have hkc (a : L) : k (baseLaurentCoeff L a) = c a := by
    change k (algebraMap (Polynomial L) (baseLaurentRing L) (C a)) = c a
    have h := RingHom.congr_fun hk (C a)
    simpa [φ] using h
  have hku : k (baseLaurentUnit L : baseLaurentRing L) = (u : R) := by
    have h := RingHom.congr_fun hk X
    simpa [φ,baseLaurentUnit] using h
  have hki : k (↑(baseLaurentUnit L)⁻¹ : baseLaurentRing L) = (↑u⁻¹ : R) := by
    apply ringHom_maps_inverse_unit k (baseLaurentUnit L) u⁻¹
    simpa only [inv_inv] using hku
  have hi : (k.comp (baseLaurentInversion L)).comp
      (algebraMap (Polynomial L) (baseLaurentRing L)) =
        Polynomial.eval₂RingHom c (↑u⁻¹ : R) := by
    apply Polynomial.ringHom_ext
    · intro a
      change k (baseLaurentInversion L (baseLaurentCoeff L a)) =
        Polynomial.eval₂RingHom c (↑u⁻¹ : R) (C a)
      rw [baseLaurentInversion_coeff,hkc]
      simp
    · change k (baseLaurentInversion L (baseLaurentUnit L : baseLaurentRing L)) =
        Polynomial.eval₂RingHom c (↑u⁻¹ : R) X
      rw [baseLaurentInversion_unit,hki]
      simp
  let q := Spec.map (CommRingCat.ofHom k)
  have hl : q ≫ baseOverlapInclusion L = Spec.map (CommRingCat.ofHom φ) := by
    have h := congrArg (fun a : Polynomial L →+* R =>
      Spec.map (CommRingCat.ofHom a)) hk
    simpa only [q,baseOverlapInclusion,CommRingCat.ofHom_comp,Spec.map_comp] using h
  have hr : q ≫ baseOverlapInclusionInfinity L =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c (↑u⁻¹ : R))) := by
    have h := congrArg (fun a : Polynomial L →+* R =>
      Spec.map (CommRingCat.ofHom a)) hi
    change q ≫ (Spec.map (CommRingCat.ofHom (baseLaurentInversion L)) ≫
      baseOverlapInclusion L) = _
    simpa only [q,baseOverlapInclusion,CommRingCat.ofHom_comp,Spec.map_comp,
      Category.assoc] using h
  unfold baseChartPoint
  change Spec.map (CommRingCat.ofHom φ) ≫ baseChartInclusion L false = _
  rw [← hl,← hr,Category.assoc,Category.assoc,base_chart_glue]

theorem base_chart_point_switch_bool {K : Type uPoint} [Field K]
    (b : Bool) (c : L →+* K) (x : K) (hx : x ≠ 0) :
    baseChartPoint b c x = baseChartPoint (!b) c x⁻¹ := by
  cases b
  · exact base_chart_point_switch c (Units.mk0 x hx)
  · have h := base_chart_point_switch c (Units.mk0 x hx)⁻¹
    simpa using h.symm

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual existence of a lift for any valuative commutative square
over the structural map of the glued projective line. -/
theorem glued_base_valuative_existence :
    ValuativeCriterion.Existence (gluedBaseStructure L) := by
  intro T
  obtain ⟨b,c,x,hx⟩ := base_chart_point_representation T.i₁
  obtain ⟨ψ,hψ : Spec.map ψ = T.i₂⟩ := Spec.homEquiv.symm.surjective T.i₂
  let f := algebraMap T.R T.K
  have he : Spec.map (CommRingCat.ofHom c) =
      Spec.map (CommRingCat.ofHom (f.comp ψ.hom)) := by
    calc
      Spec.map (CommRingCat.ofHom c) =
          baseChartPoint b c x ≫ gluedBaseStructure L :=
        (base_chart_point_structure b c x).symm
      _ = T.i₁ ≫ gluedBaseStructure L := by rw [hx]
      _ = Spec.map (CommRingCat.ofHom f) ≫ T.i₂ := T.commSq.w
      _ = Spec.map (CommRingCat.ofHom (f.comp ψ.hom)) := by
        rw [← hψ]
        simp only [CommRingCat.ofHom_comp,Spec.map_comp]
        rfl
  have hc : c = f.comp ψ.hom := congrArg
    (fun k : CommRingCat.of L ⟶ CommRingCat.of T.K => k.hom) (Spec.map_injective he)
  have hval : ∃ (b' : Bool) (y : T.R),
      baseChartPoint b' c (f y) = T.i₁ := by
    by_cases h0 : x = 0
    · exact ⟨b,0,by simpa [f,h0] using hx⟩
    · rcases (ValuationRing.iff_isInteger_or_isInteger T.R T.K).mp (inferInstance : ValuationRing T.R) x with ⟨y,hy⟩ | ⟨y,hy⟩
      · exact ⟨b,y,by rw [hy]; exact hx⟩
      · refine ⟨!b,y,?_⟩
        rw [hy,← base_chart_point_switch_bool b c x h0]
        exact hx
  obtain ⟨b',y,hy⟩ := hval
  constructor
  constructor
  refine ⟨baseChartPoint b' ψ.hom y,?_,?_⟩
  · change Spec.map (CommRingCat.ofHom f) ≫ baseChartPoint b' ψ.hom y = T.i₁
    rw [base_chart_point_functorial,← hc]
    exact hy
  · rw [base_chart_point_structure]
    exact hψ

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.base_chart_point_representation
#print axioms PaperIIClean.Manuscript.ToricGeometry.base_chart_point_switch
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_base_valuative_existence

/-! Valuative uniqueness and the finiteness conditions for the actual
glued base. The cross-chart comparison is deduced from the overlap
morphisms; it is not imposed as an abstract relation on scalar points. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

universe uVal
variable (L : Type uVal) [Field L]

set_option backward.isDefEq.respectTransparency false in
theorem base_chart_overlap_membership
    (w : Spec (CommRingCat.of (Polynomial L))) :
    baseChartInclusion L false w ∈ Set.range (baseChartInclusion L true) ↔
      w ∈ Set.range (baseOverlapInclusion L) := by
  let D := projectiveLineGlueData L
  let a : D.J := ULift.up false
  let b : D.J := ULift.up true
  have hn : a ≠ b := by
    intro h
    have he := congrArg (fun j : D.J => j.down) h
    change false = true at he
    exact Bool.noConfusion he
  have hr : Set.range (D.f a b) = Set.range (baseOverlapInclusion L) :=
    glueData'_overlap_range (twoOpenGlueData' (baseOverlapInclusion L)
      (baseOverlapInclusionInfinity L)) a b hn
  change D.ι a w ∈ Set.range (D.ι b) ↔ _
  exact (glue_chart_membership D b a w).trans
    (Iff.of_eq (congrArg (fun U : Set (Spec (CommRingCat.of (Polynomial L))) =>
      w ∈ U) hr))

set_option backward.isDefEq.respectTransparency false in
theorem base_chart_overlap_range :
    Set.range (baseOverlapInclusion L ≫ baseChartInclusion L false) =
      Set.range (baseChartInclusion L false) ∩ Set.range (baseChartInclusion L true) := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact ⟨⟨baseOverlapInclusion L w,rfl⟩,
      (base_chart_overlap_membership L _).2 ⟨w,rfl⟩⟩
  · rintro ⟨⟨w,rfl⟩,hw⟩
    obtain ⟨v,hv⟩ := (base_chart_overlap_membership L w).1 hw
    exact ⟨v,by rw [Scheme.Hom.comp_apply,hv]⟩

variable {L}
variable {R : Type uVal} [CommRing R]

set_option backward.isDefEq.respectTransparency false in
theorem base_chart_point_representation_local [IsLocalRing R]
    (f : Spec (CommRingCat.of R) ⟶ gluedProjectiveLine L) :
    ∃ (b : Bool) (c : L →+* R) (x : R), baseChartPoint b c x = f := by
  obtain ⟨b,w,hw⟩ := base_chart_jointly_surjective L (f (IsLocalRing.closedPoint R))
  have h : Set.range f ⊆ Set.range (baseChartInclusion L b) := by
    rintro z ⟨v,rfl⟩
    have hs := (IsLocalRing.specializes_closedPoint v).map f.continuous
    exact hs.mem_open (IsOpenImmersion.isOpen_range (baseChartInclusion L b)) ⟨w,hw⟩
  let l := IsOpenImmersion.lift (baseChartInclusion L b) f h
  obtain ⟨φ,hφ : Spec.map φ = l⟩ := Spec.homEquiv.symm.surjective l
  let c : L →+* R := φ.hom.comp C
  have he : Polynomial.eval₂RingHom c (φ.hom X) = φ.hom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [c]
    · simp
  refine ⟨b,c,φ.hom X,?_⟩
  unfold baseChartPoint
  rw [he]
  change Spec.map φ ≫ baseChartInclusion L b = f
  rw [hφ]
  exact IsOpenImmersion.lift_fac _ _ h

theorem base_chart_point_coordinate_eq (b : Bool) (c d : L →+* R) (x y : R)
    (h : baseChartPoint b c x = baseChartPoint b d y) : x = y := by
  have h' : Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c x)) =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom d y)) := by
    apply (cancel_mono (baseChartInclusion L b)).mp
    exact h
  have he := congrArg (fun k : CommRingCat.of (Polynomial L) ⟶ CommRingCat.of R =>
    k.hom X) (Spec.map_injective h')
  simpa using he

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem base_chart_point_cross_product (c d : L →+* R) (x y : R)
    (h : baseChartPoint false c x = baseChartPoint true d y) : x*y = 1 := by
  let f := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c x))
  let g := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom d y))
  have hfg : f ≫ baseChartInclusion L false = g ≫ baseChartInclusion L true := h
  have hs : Set.range f ⊆ Set.range (baseOverlapInclusion L) := by
    rintro z ⟨v,rfl⟩
    apply (base_chart_overlap_membership L (f v)).mp
    refine ⟨g v,?_⟩
    have he := congrArg (fun k : Spec (CommRingCat.of R) ⟶ gluedProjectiveLine L =>
      k v) hfg
    simpa only [Scheme.Hom.comp_apply] using he.symm
  let l := IsOpenImmersion.lift (baseOverlapInclusion L) f hs
  have hl : l ≫ baseOverlapInclusion L = f :=
    IsOpenImmersion.lift_fac _ _ hs
  have hr : l ≫ baseOverlapInclusionInfinity L = g := by
    apply (cancel_mono (baseChartInclusion L true)).mp
    calc
      (l ≫ baseOverlapInclusionInfinity L) ≫ baseChartInclusion L true =
          l ≫ (baseOverlapInclusionInfinity L ≫ baseChartInclusion L true) :=
        Category.assoc _ _ _
      _ = l ≫ (baseOverlapInclusion L ≫ baseChartInclusion L false) := by
        rw [base_chart_glue]
      _ = (l ≫ baseOverlapInclusion L) ≫ baseChartInclusion L false :=
        (Category.assoc _ _ _).symm
      _ = g ≫ baseChartInclusion L true := by rw [hl]; exact hfg
  obtain ⟨φ,hφ : Spec.map φ = l⟩ := Spec.homEquiv.symm.surjective l
  let k : baseLaurentRing L →+* R := φ.hom
  have hf : Spec.map (CommRingCat.ofHom
      (k.comp (algebraMap (Polynomial L) (baseLaurentRing L)))) = f := by
    have hφ' : Spec.map (CommRingCat.ofHom k) = l := hφ
    rw [CommRingCat.ofHom_comp,Spec.map_comp,hφ']
    exact hl
  have hg : Spec.map (CommRingCat.ofHom
      ((k.comp (baseLaurentInversion L)).comp
        (algebraMap (Polynomial L) (baseLaurentRing L)))) = g := by
    change l ≫ (Spec.map (CommRingCat.ofHom (baseLaurentInversion L)) ≫
      baseOverlapInclusion L) = g at hr
    have hφ' : Spec.map (CommRingCat.ofHom k) = l := hφ
    rw [CommRingCat.ofHom_comp,Spec.map_comp,CommRingCat.ofHom_comp,Spec.map_comp,hφ']
    simpa only [Category.assoc,baseOverlapInclusion] using hr
  have hx : k (baseLaurentUnit L : baseLaurentRing L) = x := by
    have h' := congrArg (fun m : CommRingCat.of (Polynomial L) ⟶ CommRingCat.of R =>
      m.hom X) (Spec.map_injective hf)
    change k (baseLaurentUnit L : baseLaurentRing L) =
      Polynomial.eval₂RingHom c x X at h'
    simpa using h'
  have hy : k (↑(baseLaurentUnit L)⁻¹ : baseLaurentRing L) = y := by
    have h' := congrArg (fun m : CommRingCat.of (Polynomial L) ⟶ CommRingCat.of R =>
      m.hom X) (Spec.map_injective hg)
    change k (baseLaurentInversion L (baseLaurentUnit L : baseLaurentRing L)) =
      Polynomial.eval₂RingHom d y X at h'
    rw [baseLaurentInversion_unit] at h'
    simpa using h'
  rw [← hx,← hy,← map_mul,(baseLaurentUnit L).mul_inv,map_one]

variable {K : Type uVal} [Field K] [Algebra R K]

theorem base_chart_point_descent (c : L →+* R) (b b' : Bool) (x y : R)
    (hf : Function.Injective (algebraMap R K))
    (h : baseChartPoint b ((algebraMap R K).comp c) (algebraMap R K x) =
      baseChartPoint b' ((algebraMap R K).comp c) (algebraMap R K y)) :
    baseChartPoint b c x = baseChartPoint b' c y := by
  cases b <;> cases b'
  · have he := hf (base_chart_point_coordinate_eq _ _ _ _ _ h)
    rw [he]
  · have he := base_chart_point_cross_product _ _ _ _ h
    have hxy : x*y = 1 := hf (by simpa only [map_mul,map_one] using he)
    let u : Rˣ := Units.mkOfMulEqOne x y hxy
    exact base_chart_point_switch c u
  · have he := base_chart_point_cross_product _ _ _ _ h.symm
    have hyx : y*x = 1 := hf (by simpa only [map_mul,map_one] using he)
    let u : Rˣ := Units.mkOfMulEqOne y x hyx
    exact (base_chart_point_switch c u).symm
  · have he := hf (base_chart_point_coordinate_eq _ _ _ _ _ h)
    rw [he]

variable (L)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem glued_base_valuative_uniqueness :
    ValuativeCriterion.Uniqueness (gluedBaseStructure L) := by
  intro T
  constructor
  rintro ⟨l₁,hl₁,hl₁'⟩ ⟨l₂,hl₂,hl₂'⟩
  ext : 1
  dsimp at *
  obtain ⟨b,c,x,hx⟩ := base_chart_point_representation_local l₁
  obtain ⟨b',d,y,hy⟩ := base_chart_point_representation_local l₂
  have hbase : Spec.map (CommRingCat.ofHom c) =
      Spec.map (CommRingCat.ofHom d) := by
    rw [← base_chart_point_structure b c x,← base_chart_point_structure b' d y,
      hx,hy,hl₁',hl₂']
  have hc : c = d := congrArg
    (fun k : CommRingCat.of L ⟶ CommRingCat.of T.R => k.hom) (Spec.map_injective hbase)
  subst d
  have hgen : baseChartPoint b ((algebraMap T.R T.K).comp c) (algebraMap T.R T.K x) =
      baseChartPoint b' ((algebraMap T.R T.K).comp c) (algebraMap T.R T.K y) := by
    rw [← base_chart_point_functorial,← base_chart_point_functorial,hx,hy,hl₁,hl₂]
  exact hx.symm.trans ((base_chart_point_descent c b b' x y
    (IsFractionRing.injective T.R T.K) hgen).trans hy)

theorem glued_base_compact : CompactSpace (gluedProjectiveLine L) := by
  apply isCompact_univ_iff.mp
  have h : (Set.univ : Set (gluedProjectiveLine L)) =
      Set.range (baseChartInclusion L false) ∪ Set.range (baseChartInclusion L true) := by
    ext z
    constructor
    · intro _
      obtain ⟨b,w,hw⟩ := base_chart_jointly_surjective L z
      cases b
      · exact Or.inl ⟨w,hw⟩
      · exact Or.inr ⟨w,hw⟩
    · intro _
      trivial
  rw [h]
  exact (isCompact_range (baseChartInclusion L false).continuous).union
    (isCompact_range (baseChartInclusion L true).continuous)

theorem glued_base_quasiCompact : QuasiCompact (gluedBaseStructure L) :=
  (quasiCompact_iff_compactSpace _).2 (glued_base_compact L)

set_option backward.isDefEq.respectTransparency false in
theorem glued_base_quasiSeparatedSpace : QuasiSeparatedSpace (gluedProjectiveLine L) := by
  let U : Bool → (gluedProjectiveLine L).Opens := fun b => (baseChartInclusion L b).opensRange
  have hU : TopologicalSpace.IsOpenCover U := by
    apply TopologicalSpace.IsOpenCover.mk
    apply le_antisymm le_top
    intro z _
    obtain ⟨b,w,hw⟩ := base_chart_jointly_surjective L z
    apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨b,⟨w,hw⟩⟩
  apply Scheme.quasiSeparatedSpace_of_isOpenCover U hU
  · intro b
    exact isAffineOpen_opensRange (baseChartInclusion L b)
  · intro b b'
    change IsCompact (Set.range (baseChartInclusion L b) ∩ Set.range (baseChartInclusion L b'))
    cases b <;> cases b'
    · rw [Set.inter_self]
      exact isCompact_range (baseChartInclusion L false).continuous
    · rw [← base_chart_overlap_range]
      exact isCompact_range (baseOverlapInclusion L ≫ baseChartInclusion L false).continuous
    · rw [Set.inter_comm,← base_chart_overlap_range]
      exact isCompact_range (baseOverlapInclusion L ≫ baseChartInclusion L false).continuous
    · rw [Set.inter_self]
      exact isCompact_range (baseChartInclusion L true).continuous

theorem glued_base_quasiSeparated : QuasiSeparated (gluedBaseStructure L) :=
  (quasiSeparated_iff_quasiSeparatedSpace _).2 (glued_base_quasiSeparatedSpace L)

theorem base_affine_finite_type : LocallyOfFiniteType (baseAffineStructure L) := by
  unfold baseAffineStructure
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  change (algebraMap L (Polynomial L)).FiniteType
  exact RingHom.finiteType_algebraMap.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem glued_base_finite_type : LocallyOfFiniteType (gluedBaseStructure L) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (projectiveLineGlueData L).openCover
  rintro ⟨b⟩
  cases b
  · change LocallyOfFiniteType (baseChartInclusion L false ≫ gluedBaseStructure L)
    rw [base_chart_structure]
    exact base_affine_finite_type L
  · change LocallyOfFiniteType (baseChartInclusion L true ≫ gluedBaseStructure L)
    rw [base_chart_structure]
    exact base_affine_finite_type L

theorem glued_base_proper : IsProper (gluedBaseStructure L) := by
  letI : QuasiCompact (gluedBaseStructure L) := glued_base_quasiCompact L
  letI : QuasiSeparated (gluedBaseStructure L) := glued_base_quasiSeparated L
  letI : LocallyOfFiniteType (gluedBaseStructure L) := glued_base_finite_type L
  apply IsProper.of_valuativeCriterion
  exact ValuativeCriterion.iff.mpr ⟨glued_base_valuative_existence (L := L),
    glued_base_valuative_uniqueness L⟩

theorem glued_curve_absolute_proper (N g : ℕ) (xi : ℚ)
    (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2) :
    IsProper (gluedCurveStructure L N g xi hd) :=
  glued_curve_proper_of_base_proper L N g xi hd (glued_base_proper L)

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_base_valuative_uniqueness
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_base_quasiSeparatedSpace
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_base_proper
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_curve_absolute_proper

/-! Genus calculation, actual coordinate algebras.
The abstract Laurent gap quotient previously computed is not yet
identified with derived sheaf cohomology. Here we prove the concrete
rank-two decompositions and restriction formulas for the actual
chart rings and the actual localized overlap. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

section QuadraticBasis
variable {R : Type*} [CommRing R]

theorem quadratic_power_basis_apply (P : Polynomial R) (hm : P.Monic)
    (hd : P.natDegree = 2) (i : Fin 2) :
    ((AdjoinRoot.powerBasisAux' hm).reindex (finCongr hd)) i =
      (AdjoinRoot.root P)^(i : ℕ) := by
  rw [Module.Basis.reindex_apply]
  let j : Fin (AdjoinRoot.powerBasis' hm).dim := (finCongr hd).symm i
  have h := (AdjoinRoot.powerBasis' hm).basis_eq_pow j
  exact h

theorem quadratic_power_basis_decomposition (P : Polynomial R) (hm : P.Monic)
    (hd : P.natDegree = 2) (x : AdjoinRoot P) :
    ∃ a b : R, x = algebraMap R (AdjoinRoot P) a +
      algebraMap R (AdjoinRoot P) b * AdjoinRoot.root P := by
  let B := (AdjoinRoot.powerBasisAux' hm).reindex (finCongr hd)
  refine ⟨B.repr x 0,B.repr x 1,?_⟩
  have h := B.sum_repr x
  rw [Fin.sum_univ_two] at h
  have h0 : B 0 = 1 := by
    exact (quadratic_power_basis_apply P hm hd 0).trans (by simp)
  have h1 : B 1 = AdjoinRoot.root P := by
    exact (quadratic_power_basis_apply P hm hd 1).trans (by simp)
  rw [h0,h1,Algebra.smul_def,Algebra.smul_def,mul_one] at h
  exact h.symm
end QuadraticBasis

variable (L : Type*) [Field L]
variable (N : ℕ) (xi : ℚ)

local notation "P" => Polynomial L
local notation "A0" => affineCoordinateRing L N xi
local notation "A1" => infinityCoordinateRing L N xi
local notation "A" => affineOverlapRing L N xi
local notation "B" => baseLaurentRing L
local notation "J" => baseLaurentToAffineOverlap L N xi
local notation "U" => affineOverlapUnit L N xi
local notation "W" => affineOverlapRoot L N xi

theorem affine_chart_decomposition (x : A0) :
    ∃ a b : P, x = algebraMap P A0 a +
      algebraMap P A0 b * AdjoinRoot.root (branchEquation L N xi) :=
  quadratic_power_basis_decomposition _ (branchEquation_monic L N xi)
    (branchEquation_degree L N xi) x

theorem infinity_chart_decomposition (x : A1) :
    ∃ a b : P, x = algebraMap P A1 a +
      algebraMap P A1 b * AdjoinRoot.root (infinityEquation L N xi) :=
  quadratic_power_basis_decomposition _ (infinityEquation_monic L N xi)
    (infinityEquation_degree L N xi) x

local instance overlapLaurentAlgebra : Algebra B A :=
  (J).toAlgebra

-- Use the canonical Ore localization scalar actions, rather than a
-- competing polynomial algebra instance obtained from RingHom.toAlgebra.
local instance overlapPolynomialTower : IsScalarTower P A0 A := by
  infer_instance

local instance overlapLaurentTower : IsScalarTower P B A := by
  apply IsScalarTower.of_algebraMap_eq'
  change baseToAffinePolynomial L N xi =
    (J).comp (algebraMap P B)
  exact (affine_base_overlap_ring_commutes L N xi).symm

local instance overlapLocalizedSubmonoid :
    IsLocalization (Algebra.algebraMapSubmonoid A0 (Submonoid.powers (X : P))) A := by
  have h : IsLocalization.Away (algebraMap P A0 X) A := by
    change IsLocalization.Away (affineBaseCoordinate L N xi) A
    infer_instance
  letI := h
  infer_instance

/-- The actual overlap ring has basis 1,W over the base Laurent ring.
The module is the genuine localization of the original chart. -/
def affineOverlapLaurentBasis : Module.Basis (Fin 2) B A :=
  (affineDoubleCoverBasis L N xi).localizationLocalization B
    (Submonoid.powers (X : P)) A

theorem affine_overlap_basis_apply (i : Fin 2) :
    affineOverlapLaurentBasis L N xi i = W^(i : ℕ) := by
  unfold affineOverlapLaurentBasis
  rw [Module.Basis.localizationLocalization_apply]
  change algebraMap A0 A
    ((AdjoinRoot.powerBasisAux' (branchEquation_monic L N xi)).reindex
      (finCongr (branchEquation_degree L N xi)) i) = _
  rw [quadratic_power_basis_apply,map_pow]
  rfl

theorem affine_overlap_decomposition (x : A) :
    ∃ a b : B, x = J a + J b * W := by
  let Q := affineOverlapLaurentBasis L N xi
  refine ⟨Q.repr x 0,Q.repr x 1,?_⟩
  have h := Q.sum_repr x
  rw [Fin.sum_univ_two] at h
  have h0 : Q 0 = 1 := (affine_overlap_basis_apply L N xi 0).trans (by simp)
  have h1 : Q 1 = W := (affine_overlap_basis_apply L N xi 1).trans (by simp)
  rw [h0,h1,Algebra.smul_def,Algebra.smul_def,mul_one] at h
  exact h.symm

theorem affine_overlap_decomposition_unique (a b c d : B)
    (h : J a + J b * W = J c + J d * W) : a = c ∧ b = d := by
  let Q := affineOverlapLaurentBasis L N xi
  have h0 : Q 0 = 1 := (affine_overlap_basis_apply L N xi 0).trans (by simp)
  have h1 : Q 1 = W := (affine_overlap_basis_apply L N xi 1).trans (by simp)
  have he : a • Q 0 + b • Q 1 = c • Q 0 + d • Q 1 := by
    rw [h0,h1,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,
      mul_one,mul_one]
    exact h
  have hh := congrArg (fun z : A => Q.repr z) he
  constructor
  · have h' := congrArg (fun z : Fin 2 →₀ B => z 0) hh
    simpa [map_add,map_smul,Module.Basis.repr_self,Finsupp.single_apply] using h'
  · have h' := congrArg (fun z : Fin 2 →₀ B => z 1) hh
    simpa [map_add,map_smul,Module.Basis.repr_self,Finsupp.single_apply] using h'

/-- The affine restriction uses the usual polynomial embedding on
each of the two summands. -/
theorem affine_restriction_pair (a b : P) :
    algebraMap A0 A (algebraMap P A0 a +
      algebraMap P A0 b * AdjoinRoot.root (branchEquation L N xi)) =
        J (algebraMap P B a) + J (algebraMap P B b)*W := by
  have he := affine_base_overlap_ring_commutes L N xi
  have ha := RingHom.congr_fun he a
  have hb := RingHom.congr_fun he b
  change J (algebraMap P B a) = algebraMap A0 A (algebraMap P A0 a) at ha
  change J (algebraMap P B b) = algebraMap A0 A (algebraMap P A0 b) at hb
  rw [map_add,map_mul,← ha,← hb]
  rfl

variable (g : ℕ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

/-- In the common overlap, the infinity restriction multiplies the
odd summand by Z^(-g-1) and inverts the base variable. -/
theorem infinity_restriction_pair (a b : P) :
    infinityToAffineOverlap L N g xi hd
      (algebraMap P A1 a + algebraMap P A1 b *
        AdjoinRoot.root (infinityEquation L N xi)) =
      J (baseLaurentInversion L (algebraMap P B a)) +
      J (baseLaurentInversion L (algebraMap P B b) *
        (↑(baseLaurentUnit L)⁻¹ : B)^(g+1))*W := by
  let h := infinityOverlapToAffineOverlap L N g xi hd
  let I := infinityOverlapRing L N xi
  let r := infinityToAffineOverlap L N g xi hd
  have he := infinity_base_overlap_ring_commutes L N g xi hd
  have ha := RingHom.congr_fun he a
  have hb := RingHom.congr_fun he b
  change h (algebraMap A1 I (algebraMap P A1 a)) =
    J (baseLaurentInversion L (algebraMap P B a)) at ha
  change h (algebraMap A1 I (algebraMap P A1 b)) =
    J (baseLaurentInversion L (algebraMap P B b)) at hb
  rw [infinity_overlap_map_lift] at ha hb
  have hw : r (AdjoinRoot.root (infinityEquation L N xi)) =
      W*(↑U⁻¹ : A)^(g+1) := by
    have hh := infinity_overlap_map_w L N g xi hd
    change h (algebraMap A1 I (AdjoinRoot.root (infinityEquation L N xi))) = _ at hh
    rw [infinity_overlap_map_lift] at hh
    exact hh
  change r _ = _
  rw [map_add,map_mul,ha,hb,hw,map_mul,map_pow,baseLaurentToAffineOverlap_inv]
  ring

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.quadratic_power_basis_decomposition
#print axioms PaperIIClean.Manuscript.ToricGeometry.affineOverlapLaurentBasis
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_overlap_decomposition
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_overlap_decomposition_unique
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_restriction_pair
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_restriction_pair

/-! The images of the actual polynomial restrictions in Laurent
coefficient space. Both inclusions are proved, including a polynomial
preimage for every allowed monomial. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section

variable (L : Type*) [Field L]

def laurentCoefficientEquiv : LaurentPolynomial L ≃ₗ[L] (ℤ →₀ L) where
  toFun := AddMonoidAlgebra.coeff
  invFun := AddMonoidAlgebra.ofCoeff
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def positiveLaurentRestriction : Polynomial L →ₗ[L] (ℤ →₀ L) :=
  (laurentCoefficientEquiv L).toLinearMap.comp (Polynomial.toLaurentAlg (R := L)).toLinearMap

def shiftedNegativeLaurentRestriction (k : ℕ) : Polynomial L →ₗ[L] (ℤ →₀ L) where
  toFun p := (LaurentPolynomial.invert (Polynomial.toLaurent p) *
    LaurentPolynomial.T (-(k : ℤ))).coeff
  map_add' p q := by
    rw [map_add,map_add,add_mul,AddMonoidAlgebra.coeff_add]
  map_smul' c p := by
    change (LaurentPolynomial.invert (Polynomial.toLaurentAlg (R := L) (c • p)) *
      LaurentPolynomial.T (-(k : ℤ))).coeff = _
    rw [map_smul,map_smul,smul_mul_assoc,AddMonoidAlgebra.coeff_smul]
    rfl

theorem positive_laurent_restriction_monomial (n : ℕ) (c : L) :
    positiveLaurentRestriction L (Polynomial.monomial n c) = Finsupp.single (n : ℤ) c := by
  change (Polynomial.toLaurent (Polynomial.monomial n c)).coeff = _
  rw [Polynomial.toLaurent_C_mul_T,← LaurentPolynomial.single_eq_C_mul_T]
  rfl

theorem shifted_negative_laurent_restriction_monomial (k n : ℕ) (c : L) :
    shiftedNegativeLaurentRestriction L k (Polynomial.monomial n c) =
      Finsupp.single (-(n : ℤ)-(k : ℤ)) c := by
  change (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.monomial n c)) *
    LaurentPolynomial.T (-(k : ℤ))).coeff = _
  rw [Polynomial.toLaurent_C_mul_T,map_mul,LaurentPolynomial.invert_C,
    LaurentPolynomial.invert_T,mul_assoc,← LaurentPolynomial.T_add]
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  rfl

theorem positive_laurent_restriction_range :
    LinearMap.range (positiveLaurentRestriction L) =
      Finsupp.supported L L {n : ℤ | 0 ≤ n} := by
  apply le_antisymm
  · rintro x ⟨p,rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact Submodule.add_mem _ hp hq
    | monomial n c =>
      rw [positive_laurent_restriction_monomial]
      exact Finsupp.single_mem_supported L c (by change 0 ≤ (n : ℤ); omega)
  · rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,hn,rfl⟩
    change 0 ≤ n at hn
    refine ⟨Polynomial.monomial n.toNat 1,?_⟩
    rw [positive_laurent_restriction_monomial,Int.toNat_of_nonneg hn]

theorem shifted_negative_laurent_restriction_range (k : ℕ) :
    LinearMap.range (shiftedNegativeLaurentRestriction L k) =
      Finsupp.supported L L {n : ℤ | n ≤ -(k : ℤ)} := by
  apply le_antisymm
  · rintro x ⟨p,rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact Submodule.add_mem _ hp hq
    | monomial n c =>
      rw [shifted_negative_laurent_restriction_monomial]
      exact Finsupp.single_mem_supported L c (by
        change -(n : ℤ)-(k : ℤ) ≤ -(k : ℤ)
        omega)
  · rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,hn,rfl⟩
    change n ≤ -(k : ℤ) at hn
    let m := (-(k : ℤ)-n).toNat
    have hm : -(m : ℤ)-(k : ℤ) = n := by
      dsimp [m]
      omega
    refine ⟨Polynomial.monomial m 1,?_⟩
    rw [shifted_negative_laurent_restriction_monomial,hm]

/-- The sum of the genuine polynomial restriction images gives the
previously audited abstract odd Čech image. -/
theorem actual_laurent_odd_image (g : ℕ) :
    LinearMap.range (positiveLaurentRestriction L) ⊔
      LinearMap.range (shiftedNegativeLaurentRestriction L (g+1)) =
        cechOddImage L g := by
  rw [positive_laurent_restriction_range,shifted_negative_laurent_restriction_range]
  unfold cechOddImage
  have h : {n : ℤ | n ≤ -((g+1 : ℕ) : ℤ)} =
      {n : ℤ | n ≤ -(g : ℤ)-1} := by
    ext n
    change (n ≤ -((g+1 : ℕ) : ℤ)) ↔ (n ≤ -(g : ℤ)-1)
    omega
  rw [h]

theorem actual_laurent_even_image :
    LinearMap.range (positiveLaurentRestriction L) ⊔
      LinearMap.range (shiftedNegativeLaurentRestriction L 0) = ⊤ := by
  rw [positive_laurent_restriction_range,shifted_negative_laurent_restriction_range]
  simpa using cech_even_image_top L

theorem actual_laurent_odd_cokernel_dimension (g : ℕ) :
    Module.finrank L ((ℤ →₀ L) ⧸
      (LinearMap.range (positiveLaurentRestriction L) ⊔
        LinearMap.range (shiftedNegativeLaurentRestriction L (g+1)))) = g := by
  rw [actual_laurent_odd_image]
  exact cech_odd_cokernel_dimension L g

/-- The inverse of the coordinate in the actual localized base is
the Laurent monomial of exponent -1. -/
theorem base_laurent_comparison_inverse_coordinate :
    baseLaurentComparison L (↑(baseLaurentUnit L)⁻¹ : baseLaurentRing L) =
      LaurentPolynomial.T (-1) := by
  have h : baseLaurentComparison L (↑(baseLaurentUnit L)⁻¹ : baseLaurentRing L) *
      LaurentPolynomial.T 1 = 1 := by
    rw [← base_laurent_comparison_coordinate L,← map_mul,Units.inv_mul,map_one]
  calc
    baseLaurentComparison L (↑(baseLaurentUnit L)⁻¹ : baseLaurentRing L) =
        baseLaurentComparison L (↑(baseLaurentUnit L)⁻¹ : baseLaurentRing L) *
          (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
      rw [← LaurentPolynomial.T_add]
      simp
    _ = LaurentPolynomial.T (-1) := by rw [← mul_assoc,h,one_mul]

theorem base_laurent_comparison_inversion (x : baseLaurentRing L) :
    baseLaurentComparison L (baseLaurentInversion L x) =
      LaurentPolynomial.invert (baseLaurentComparison L x) := by
  have h : (baseLaurentComparison L).toRingHom.comp (baseLaurentInversion L) =
      (LaurentPolynomial.invert (R := L)).toRingHom.comp
        (baseLaurentComparison L).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : Polynomial L))
    apply Polynomial.ringHom_ext
    · intro c
      change baseLaurentComparison L (baseLaurentInversion L (baseLaurentCoeff L c)) =
        LaurentPolynomial.invert (baseLaurentComparison L (baseLaurentCoeff L c))
      rw [baseLaurentInversion_coeff,base_laurent_comparison_constant,LaurentPolynomial.invert_C]
    · change baseLaurentComparison L (baseLaurentInversion L (baseLaurentUnit L :
        baseLaurentRing L)) = LaurentPolynomial.invert
          (baseLaurentComparison L (baseLaurentUnit L : baseLaurentRing L))
      rw [baseLaurentInversion_unit,base_laurent_comparison_inverse_coordinate,
        base_laurent_comparison_coordinate,LaurentPolynomial.invert_T]
  exact RingHom.congr_fun h x

theorem base_laurent_comparison_shifted_inversion (k : ℕ) (p : Polynomial L) :
    (baseLaurentComparison L (baseLaurentInversion L
      (algebraMap (Polynomial L) (baseLaurentRing L) p) *
      (↑(baseLaurentUnit L)⁻¹ : baseLaurentRing L)^k)).coeff =
        shiftedNegativeLaurentRestriction L k p := by
  rw [map_mul,map_pow,base_laurent_comparison_inverse_coordinate,
    base_laurent_comparison_inversion,base_laurent_comparison_polynomial,
    LaurentPolynomial.T_pow]
  change (LaurentPolynomial.invert (Polynomial.toLaurent p) *
    LaurentPolynomial.T ((k : ℤ)*(-1))).coeff =
      (LaurentPolynomial.invert (Polynomial.toLaurent p) *
        LaurentPolynomial.T (-(k : ℤ))).coeff
  rw [mul_neg_one]

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.positive_laurent_restriction_range
#print axioms PaperIIClean.Manuscript.ToricGeometry.shifted_negative_laurent_restriction_range
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_laurent_odd_cokernel_dimension
#print axioms PaperIIClean.Manuscript.ToricGeometry.base_laurent_comparison_inversion
#print axioms PaperIIClean.Manuscript.ToricGeometry.base_laurent_comparison_shifted_inversion

/-! Actual two-chart Cech cokernel. The coefficient space is connected
to the actual overlap by a linear equivalence; the kernel of its gap
projection is exactly the sum of the actual chart restriction images.
This proves the coordinate-ring Cech dimension, not yet the derived
sheaf-cohomology comparison. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

variable (L : Type*) [Field L]
variable (N : ℕ) (xi : ℚ)
local notation "P" => Polynomial L
local notation "A0" => affineCoordinateRing L N xi
local notation "A1" => infinityCoordinateRing L N xi
local notation "A" => affineOverlapRing L N xi
local notation "B" => baseLaurentRing L
local notation "J" => baseLaurentToAffineOverlap L N xi
local notation "W" => affineOverlapRoot L N xi
local notation "M" => (ℤ →₀ L)

-- Prove L-linearity directly using the already verified comparison
-- on constants. This avoids requiring a compatibleSMul instance
-- between the two different constructions of the Laurent algebra.
def baseLaurentFieldLinearEquiv : B ≃ₗ[L] LaurentPolynomial L where
  toEquiv := (baseLaurentComparison L).toEquiv
  map_add' x y := map_add (baseLaurentComparison L) x y
  map_smul' c x := by
    change baseLaurentComparison L (c • x) = c • baseLaurentComparison L x
    have hc : baseLaurentComparison L (algebraMap L B c) =
        LaurentPolynomial.C c := base_laurent_comparison_constant L c
    rw [Algebra.smul_def,map_mul,hc,LaurentPolynomial.smul_eq_C_mul]

def baseLaurentCoefficientEquiv : B ≃ₗ[L] M :=
  (baseLaurentFieldLinearEquiv L).trans (laurentCoefficientEquiv L)

theorem base_laurent_coefficient_equiv_apply (x : B) :
    baseLaurentCoefficientEquiv L x = (baseLaurentComparison L x).coeff := rfl

theorem base_laurent_coefficient_positive (a : P) :
    baseLaurentCoefficientEquiv L (algebraMap P B a) =
      positiveLaurentRestriction L a := by
  rw [base_laurent_coefficient_equiv_apply,base_laurent_comparison_polynomial]
  rfl

def actualOverlapPairLinear : (B × B) →ₗ[L] A where
  toFun p := J p.1 + J p.2 * W
  map_add' p q := by
    change J (p.1+q.1) + J (p.2+q.2)*W =
      (J p.1+J p.2*W)+(J q.1+J q.2*W)
    rw [map_add,map_add]
    ring
  map_smul' c p := by
    change J (c • p.1) + J (c • p.2)*W =
      c • (J p.1+J p.2*W)
    simp only [Algebra.smul_def,map_mul]
    have h : J (algebraMap L B c) = algebraMap L A c :=
      baseLaurentToAffineOverlap_coeff L N xi c
    rw [h]
    ring

theorem actual_overlap_pair_bijective :
    Function.Bijective (actualOverlapPairLinear L N xi) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    change J a + J b*W = J c + J d*W at h
    obtain ⟨ha,hb⟩ := affine_overlap_decomposition_unique L N xi a b c d h
    exact Prod.ext ha hb
  · intro x
    obtain ⟨a,b,h⟩ := affine_overlap_decomposition L N xi x
    exact ⟨(a,b),h.symm⟩

def actualOverlapPairEquiv : (B × B) ≃ₗ[L] A :=
  LinearEquiv.ofBijective (actualOverlapPairLinear L N xi)
    (actual_overlap_pair_bijective L N xi)

def actualOverlapCoordinates : A ≃ₗ[L] (M × M) :=
  (actualOverlapPairEquiv L N xi).symm.trans
    ((baseLaurentCoefficientEquiv L).prodCongr (baseLaurentCoefficientEquiv L))

theorem actual_overlap_coordinates_pair (a b : B) :
    actualOverlapCoordinates L N xi (J a + J b*W) =
      (baseLaurentCoefficientEquiv L a,baseLaurentCoefficientEquiv L b) := by
  let e := actualOverlapPairEquiv L N xi
  have h : e (a,b) = J a + J b*W := rfl
  rw [← h]
  change ((baseLaurentCoefficientEquiv L).prodCongr (baseLaurentCoefficientEquiv L))
    (e.symm (e (a,b))) = _
  rw [e.symm_apply_apply]
  rfl

def actualAffineRestriction : A0 →ₗ[L] A :=
  (IsScalarTower.toAlgHom L A0 A).toLinearMap

def actualAffinePair (a b : P) : A0 :=
  algebraMap P A0 a + algebraMap P A0 b * AdjoinRoot.root (branchEquation L N xi)

def actualInfinityPair (a b : P) : A1 :=
  algebraMap P A1 a + algebraMap P A1 b * AdjoinRoot.root (infinityEquation L N xi)

theorem actual_affine_restriction_coordinates (a b : P) :
    actualOverlapCoordinates L N xi
      (actualAffineRestriction L N xi (actualAffinePair L N xi a b)) =
      (positiveLaurentRestriction L a,positiveLaurentRestriction L b) := by
  change actualOverlapCoordinates L N xi
    (algebraMap A0 A (actualAffinePair L N xi a b)) = _
  unfold actualAffinePair
  rw [affine_restriction_pair,actual_overlap_coordinates_pair,
    base_laurent_coefficient_positive,base_laurent_coefficient_positive]

variable (g : ℕ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

def actualInfinityRestrictionAlg : A1 →ₐ[L] A where
  toRingHom := infinityToAffineOverlap L N g xi hd
  commutes' c := by
    have h := infinity_overlap_map_coeff L N g xi hd c
    change infinityOverlapToAffineOverlap L N g xi hd
      (algebraMap A1 (infinityOverlapRing L N xi) (algebraMap L A1 c)) =
        algebraMap L A c at h
    rw [infinity_overlap_map_lift] at h
    exact h

def actualInfinityRestriction : A1 →ₗ[L] A :=
  (actualInfinityRestrictionAlg L N xi g hd).toLinearMap

theorem actual_infinity_restriction_coordinates (a b : P) :
    actualOverlapCoordinates L N xi
      (actualInfinityRestriction L N xi g hd (actualInfinityPair L N xi a b)) =
      (shiftedNegativeLaurentRestriction L 0 a,
        shiftedNegativeLaurentRestriction L (g+1) b) := by
  change actualOverlapCoordinates L N xi
    (infinityToAffineOverlap L N g xi hd (actualInfinityPair L N xi a b)) = _
  unfold actualInfinityPair
  rw [infinity_restriction_pair,actual_overlap_coordinates_pair]
  apply Prod.ext
  · have h := base_laurent_comparison_shifted_inversion L 0 a
    simpa only [base_laurent_coefficient_equiv_apply,pow_zero,mul_one] using h
  · change baseLaurentCoefficientEquiv L (baseLaurentInversion L (algebraMap P B b) *
        (↑(baseLaurentUnit L)⁻¹ : B)^(g+1)) =
        shiftedNegativeLaurentRestriction L (g+1) b
    rw [base_laurent_coefficient_equiv_apply]
    exact base_laurent_comparison_shifted_inversion L (g+1) b

def actualCechImage : Submodule L A :=
  LinearMap.range (actualAffineRestriction L N xi) ⊔
    LinearMap.range (actualInfinityRestriction L N xi g hd)

def actualCechGapProjection :
    A →ₗ[L] Finsupp.supported L L (cechLaurentGap g) :=
  (cechGapProjection L g).comp
    ((LinearMap.snd L M M).comp (actualOverlapCoordinates L N xi).toLinearMap)

theorem actual_cech_gap_apply (x : A) :
    actualCechGapProjection L N xi g x =
      cechGapProjection L g (actualOverlapCoordinates L N xi x).2 := rfl

theorem actual_cech_gap_surjective :
    Function.Surjective (actualCechGapProjection L N xi g) := by
  intro y
  obtain ⟨b,hb⟩ := cech_gap_projection_surjective L g y
  refine ⟨(actualOverlapCoordinates L N xi).symm (0,b),?_⟩
  rw [actual_cech_gap_apply,LinearEquiv.apply_symm_apply]
  exact hb

set_option maxHeartbeats 8000000 in
theorem actual_cech_gap_kernel :
    LinearMap.ker (actualCechGapProjection L N xi g) =
      actualCechImage L N xi g hd := by
  ext x
  constructor
  · intro hx
    let q := actualOverlapCoordinates L N xi x
    have ho : q.2 ∈ cechOddImage L g := by
      rw [← cech_gap_projection_kernel,LinearMap.mem_ker]
      exact hx
    rw [← actual_laurent_odd_image] at ho
    have he : q.1 ∈ LinearMap.range (positiveLaurentRestriction L) ⊔
        LinearMap.range (shiftedNegativeLaurentRestriction L 0) := by
      rw [actual_laurent_even_image]
      trivial
    obtain ⟨e0,⟨a0,ha0⟩,e1,⟨a1,ha1⟩,heq⟩ := Submodule.mem_sup.mp he
    obtain ⟨o0,⟨b0,hb0⟩,o1,⟨b1,hb1⟩,hoq⟩ := Submodule.mem_sup.mp ho
    let y0 := actualAffinePair L N xi a0 b0
    let y1 := actualInfinityPair L N xi a1 b1
    apply Submodule.mem_sup.mpr
    refine ⟨actualAffineRestriction L N xi y0,⟨y0,rfl⟩,
      actualInfinityRestriction L N xi g hd y1,⟨y1,rfl⟩,?_⟩
    apply (actualOverlapCoordinates L N xi).injective
    rw [map_add]
    change actualOverlapCoordinates L N xi
      (actualAffineRestriction L N xi (actualAffinePair L N xi a0 b0)) +
      actualOverlapCoordinates L N xi
        (actualInfinityRestriction L N xi g hd (actualInfinityPair L N xi a1 b1)) = q
    rw [actual_affine_restriction_coordinates,actual_infinity_restriction_coordinates,
      ha0,hb0,ha1,hb1]
    exact Prod.ext heq hoq
  · intro hx
    obtain ⟨v,⟨y0,rfl⟩,w,⟨y1,rfl⟩,h⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a0,b0,hy0⟩ := affine_chart_decomposition L N xi y0
    obtain ⟨a1,b1,hy1⟩ := infinity_chart_decomposition L N xi y1
    change y0 = actualAffinePair L N xi a0 b0 at hy0
    change y1 = actualInfinityPair L N xi a1 b1 at hy1
    rw [LinearMap.mem_ker,actual_cech_gap_apply,← h,hy0,hy1,map_add,
      actual_affine_restriction_coordinates,actual_infinity_restriction_coordinates]
    change cechGapProjection L g
      (positiveLaurentRestriction L b0 + shiftedNegativeLaurentRestriction L (g+1) b1) = 0
    apply LinearMap.mem_ker.mp
    rw [cech_gap_projection_kernel,← actual_laurent_odd_image]
    exact Submodule.add_mem_sup ⟨b0,rfl⟩ ⟨b1,rfl⟩

set_option maxHeartbeats 10000000 in
def actualCechCokernelEquiv :
    (A ⧸ actualCechImage L N xi g hd) ≃ₗ[L] (Fin g →₀ L) := by
  have h := @cech_quotient_equiv_nonempty L A
    (↥(Finsupp.supported L L (cechLaurentGap g)))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (actualCechImage L N xi g hd) (actualCechGapProjection L N xi g)
    (actual_cech_gap_surjective L N xi g) (actual_cech_gap_kernel L N xi g hd)
  let e : (A ⧸ actualCechImage L N xi g hd) ≃ₗ[L]
      ↥(Finsupp.supported L L (cechLaurentGap g)) := Classical.choice h
  exact e.trans ((cechGapSupportedEquiv L g).trans (cechGapIndexEquiv L g))

theorem actual_cech_cokernel_dimension :
    Module.finrank L (A ⧸ actualCechImage L N xi g hd) = g := by
  calc
    Module.finrank L (A ⧸ actualCechImage L N xi g hd) =
      Module.finrank L (Fin g →₀ L) := LinearEquiv.finrank_eq
        (actualCechCokernelEquiv L N xi g hd)
    _ = g := by simp

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.actualOverlapCoordinates
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_affine_restriction_coordinates
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_infinity_restriction_coordinates
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_cech_gap_kernel
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_cech_cokernel_dimension

/-! The affine cover on the actual glued scheme, including the
intersection as an affine open. The structure-sheaf section rings
on these opens are canonically the chart coordinate rings.
No derived sheaf cohomology or Jacobian theorem is assumed. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe uSections

section TwoChartSections
variable {X Y O : Scheme.{uSections}} (i : O ⟶ X) (j : O ⟶ Y)
variable [IsOpenImmersion i] [IsOpenImmersion j]
local notation "D" => twoOpenGlueData i j

def twoChartLeft : X ⟶ (D).glued := (D).ι (ULift.up false)
def twoChartRight : Y ⟶ (D).glued := (D).ι (ULift.up true)

set_option backward.isDefEq.respectTransparency false in
instance twoChartLeft_open : IsOpenImmersion (twoChartLeft i j) :=
  (D).ι_isOpenImmersion (ULift.up false)

set_option backward.isDefEq.respectTransparency false in
instance twoChartRight_open : IsOpenImmersion (twoChartRight i j) :=
  (D).ι_isOpenImmersion (ULift.up true)

theorem two_chart_glue :
    i ≫ twoChartLeft i j = j ≫ twoChartRight i j :=
  twoOpenGlue_condition i j

theorem two_chart_jointly_surjective (z : (D).glued) :
    z ∈ Set.range (twoChartLeft i j) ∪ Set.range (twoChartRight i j) := by
  obtain ⟨a,w,hw⟩ := (D).ι_jointly_surjective z
  rcases a with ⟨b⟩
  cases b
  · exact Or.inl ⟨w,hw⟩
  · exact Or.inr ⟨w,hw⟩

set_option backward.isDefEq.respectTransparency false in
theorem two_chart_overlap_membership (w : X) :
    twoChartLeft i j w ∈ Set.range (twoChartRight i j) ↔ w ∈ Set.range i := by
  let a : (D).J := ULift.up false
  let b : (D).J := ULift.up true
  have hn : a ≠ b := by
    intro h
    have he := congrArg (fun k : (D).J => k.down) h
    change false = true at he
    exact Bool.noConfusion he
  have hr : Set.range ((D).f a b) = Set.range i :=
    glueData'_overlap_range (twoOpenGlueData' i j) a b hn
  change (D).ι a w ∈ Set.range ((D).ι b) ↔ _
  exact (glue_chart_membership D b a w).trans
    (Iff.of_eq (congrArg (fun U : Set X => w ∈ U) hr))

set_option backward.isDefEq.respectTransparency false in
theorem two_chart_overlap_range :
    Set.range (i ≫ twoChartLeft i j) =
      Set.range (twoChartLeft i j) ∩ Set.range (twoChartRight i j) := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact ⟨⟨i w,rfl⟩,(two_chart_overlap_membership i j _).2 ⟨w,rfl⟩⟩
  · rintro ⟨⟨w,rfl⟩,hw⟩
    obtain ⟨v,hv⟩ := (two_chart_overlap_membership i j w).1 hw
    exact ⟨v,by rw [Scheme.Hom.comp_apply,hv]⟩

theorem two_chart_open_cover :
    (twoChartLeft i j).opensRange ⊔ (twoChartRight i j).opensRange = ⊤ := by
  apply le_antisymm le_top
  intro z _
  exact two_chart_jointly_surjective i j z

theorem two_chart_open_intersection :
    (i ≫ twoChartLeft i j).opensRange =
      (twoChartLeft i j).opensRange ⊓ (twoChartRight i j).opensRange :=
  TopologicalSpace.Opens.ext (two_chart_overlap_range i j)

/-- Affineness is proved on the actual opens, not on abstract
substitute objects. These are the hypotheses for the affine-cover
Cech-to-derived-cohomology comparison. -/
theorem two_chart_affine_cover [IsAffine X] [IsAffine Y] [IsAffine O] :
    IsAffineOpen (twoChartLeft i j).opensRange ∧
      IsAffineOpen (twoChartRight i j).opensRange ∧
      IsAffineOpen ((twoChartLeft i j).opensRange ⊓ (twoChartRight i j).opensRange) := by
  refine ⟨isAffineOpen_opensRange _,isAffineOpen_opensRange _,?_⟩
  rw [← two_chart_open_intersection]
  exact isAffineOpen_opensRange _

end TwoChartSections

section SectionNaturality
variable {R S : CommRingCat.{uSections}} {C : Scheme.{uSections}}

/-- Canonical structure-sheaf section comparison for an affine
open immersion, using the actual Spec-global sections adjunction. -/
def affineOpenSectionIso (f : Spec R ⟶ C) [IsOpenImmersion f] :
    Γ(C, f ''ᵁ ⊤) ≅ R :=
  f.appIso ⊤ ≪≫ Scheme.ΓSpecIso R

theorem affine_open_section_hom (f : Spec R ⟶ C) [IsOpenImmersion f] :
    (affineOpenSectionIso f).hom =
      f.appLE (f ''ᵁ ⊤) ⊤ (f.preimage_image_eq ⊤).ge ≫ (Scheme.ΓSpecIso R).hom := by
  change (f.appIso ⊤).hom ≫ _ = _
  rw [Scheme.Hom.appIso_hom']

theorem affine_image_top_subset (r : Spec S ⟶ Spec R) (f : Spec R ⟶ C)
    [IsOpenImmersion f] [IsOpenImmersion r] :
    (r ≫ f) ''ᵁ ⊤ ≤ f ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Hom.image_top_eq_opensRange]
  rintro z ⟨w,rfl⟩
  exact ⟨r w,rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem affine_open_sections_restriction (a : R ⟶ S) (f : Spec R ⟶ C)
    [IsOpenImmersion f] [IsOpenImmersion (Spec.map a)] :
    C.presheaf.map (homOfLE (affine_image_top_subset (Spec.map a) f)).op ≫
        (affineOpenSectionIso (Spec.map a ≫ f)).hom =
      (affineOpenSectionIso f).hom ≫ a := by
  rw [affine_open_section_hom,affine_open_section_hom]
  rw [← Category.assoc,Scheme.Hom.map_appLE,Category.assoc]
  rw [← Scheme.ΓSpecIso_naturality a,← Category.assoc]
  have htop : (Spec.map a).appTop = (Spec.map a).appLE ⊤ ⊤ (by simp) := by
    simp [Scheme.Hom.appLE]
  rw [htop,Scheme.Hom.appLE_comp_appLE]

end SectionNaturality

variable (L : Type uSections) [Field L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "A0" => affineCoordinateRing L N xi
local notation "A1" => infinityCoordinateRing L N xi
local notation "A" => affineOverlapRing L N xi
local notation "i" => affineOverlapInclusion L N xi
local notation "j" => commonOverlapInfinity L N g xi hd
local notation "C" => gluedQuotientCurve L N g xi hd

def curveAffineChartInclusion : Spec (CommRingCat.of A0) ⟶ C :=
  twoChartLeft i j

def curveInfinityChartInclusion : Spec (CommRingCat.of A1) ⟶ C :=
  twoChartRight i j

instance curveAffineChartInclusion_open :
    IsOpenImmersion (curveAffineChartInclusion L N g xi hd) :=
  twoChartLeft_open i j

instance curveInfinityChartInclusion_open :
    IsOpenImmersion (curveInfinityChartInclusion L N g xi hd) :=
  twoChartRight_open i j

theorem curve_affine_open_cover :
    (curveAffineChartInclusion L N g xi hd).opensRange ⊔
      (curveInfinityChartInclusion L N g xi hd).opensRange = ⊤ :=
  two_chart_open_cover i j

theorem curve_affine_open_intersection :
    (i ≫ curveAffineChartInclusion L N g xi hd).opensRange =
      (curveAffineChartInclusion L N g xi hd).opensRange ⊓
        (curveInfinityChartInclusion L N g xi hd).opensRange :=
  two_chart_open_intersection i j

theorem curve_affine_cover_acyclic_prerequisites :
    IsAffineOpen (curveAffineChartInclusion L N g xi hd).opensRange ∧
      IsAffineOpen (curveInfinityChartInclusion L N g xi hd).opensRange ∧
      IsAffineOpen ((curveAffineChartInclusion L N g xi hd).opensRange ⊓
        (curveInfinityChartInclusion L N g xi hd).opensRange) :=
  two_chart_affine_cover i j

theorem curve_overlap_glue :
    i ≫ curveAffineChartInclusion L N g xi hd =
      j ≫ curveInfinityChartInclusion L N g xi hd :=
  two_chart_glue i j

theorem curve_common_overlap_spec_map :
    j = Spec.map (CommRingCat.ofHom (infinityToAffineOverlap L N g xi hd)) := by
  change Spec.map (CommRingCat.ofHom (infinityOverlapToAffineOverlap L N g xi hd)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A1 (infinityOverlapRing L N xi))) = _
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : (infinityOverlapToAffineOverlap L N g xi hd).comp
      (algebraMap A1 (infinityOverlapRing L N xi)) =
        infinityToAffineOverlap L N g xi hd := by
    apply RingHom.ext
    intro x
    exact infinity_overlap_map_lift L N g xi hd x
  rw [h]

def curveAffineSectionIso :
    Γ(C, (curveAffineChartInclusion L N g xi hd) ''ᵁ ⊤) ≅ CommRingCat.of A0 :=
  affineOpenSectionIso (curveAffineChartInclusion L N g xi hd)

def curveInfinitySectionIso :
    Γ(C, (curveInfinityChartInclusion L N g xi hd) ''ᵁ ⊤) ≅ CommRingCat.of A1 :=
  affineOpenSectionIso (curveInfinityChartInclusion L N g xi hd)

def curveOverlapSectionIso :
    Γ(C, (i ≫ curveAffineChartInclusion L N g xi hd) ''ᵁ ⊤) ≅ CommRingCat.of A :=
  affineOpenSectionIso (i ≫ curveAffineChartInclusion L N g xi hd)

theorem curve_affine_section_restriction :
    (C).presheaf.map (homOfLE (affine_image_top_subset i
      (curveAffineChartInclusion L N g xi hd))).op ≫
        (curveOverlapSectionIso L N g xi hd).hom =
      (curveAffineSectionIso L N g xi hd).hom ≫
        CommRingCat.ofHom (algebraMap A0 A) :=
  affine_open_sections_restriction (CommRingCat.ofHom (algebraMap A0 A))
    (curveAffineChartInclusion L N g xi hd)

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_affine_cover_acyclic_prerequisites
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_open_sections_restriction
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_common_overlap_spec_map
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_affine_section_restriction

/-! Finish the identification of the actual two-open structure-sheaf
Cech complex. The field-module structures below are transported along
the canonical Spec section isomorphisms. Both linear restriction maps
are proved to be the corresponding structure-sheaf maps, not merely
chosen maps with the required dimensions. Derived cohomology remains
a separate comparison theorem. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe uCechSections

section Transport
variable {R S : CommRingCat.{uCechSections}} {X : Scheme.{uCechSections}}

set_option backward.isDefEq.respectTransparency false in
theorem affine_open_sections_restriction_of_comp_eq (a : R ⟶ S)
    (f : Spec R ⟶ X) (k : Spec S ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion k] [IsOpenImmersion (Spec.map a)]
    (h : k = Spec.map a ≫ f) (e : k ''ᵁ ⊤ ≤ f ''ᵁ ⊤) :
    X.presheaf.map (homOfLE e).op ≫ (affineOpenSectionIso k).hom =
      (affineOpenSectionIso f).hom ≫ a := by
  subst k
  exact affine_open_sections_restriction a f

variable (L : Type uCechSections) [Field L]
variable (e : S ≅ R) [Algebra L R]

def transportedSectionAlgebra : Algebra L S :=
  (e.inv.hom.comp (algebraMap L R)).toAlgebra

def transportedSectionLinearEquiv :
    letI : Algebra L S := transportedSectionAlgebra L e
    S ≃ₗ[L] R := by
  letI : Algebra L S := transportedSectionAlgebra L e
  refine { e.commRingCatIsoToRingEquiv with map_smul' := ?_ }
  intro c x
  change e.hom (c • x) = c • e.hom x
  rw [Algebra.smul_def,Algebra.smul_def,map_mul]
  change e.hom (e.inv (algebraMap L R c)) * e.hom x =
    algebraMap L R c * e.hom x
  rw [Iso.inv_hom_id_apply]

end Transport

variable (L : Type uCechSections) [Field L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "A0" => affineCoordinateRing L N xi
local notation "A1" => infinityCoordinateRing L N xi
local notation "A" => affineOverlapRing L N xi
local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "i0" => curveAffineChartInclusion L N g xi hd
local notation "i1" => curveInfinityChartInclusion L N g xi hd
local notation "i01" => affineOverlapInclusion L N xi ≫ i0
local notation "U0" => i0 ''ᵁ ⊤
local notation "U1" => i1 ''ᵁ ⊤
local notation "U01" => i01 ''ᵁ ⊤
local notation "S0" => Γ(Xc,U0)
local notation "S1" => Γ(Xc,U1)
local notation "S01" => Γ(Xc,U01)
local notation "e0" => curveAffineSectionIso L N g xi hd
local notation "e1" => curveInfinitySectionIso L N g xi hd
local notation "e01" => curveOverlapSectionIso L N g xi hd

theorem curve_actual_open_cover :
    U0 ⊔ U1 = ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Hom.image_top_eq_opensRange]
  exact curve_affine_open_cover L N g xi hd

theorem curve_actual_open_intersection :
    U01 = U0 ⊓ U1 := by
  rw [Scheme.Hom.image_top_eq_opensRange,Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange]
  exact curve_affine_open_intersection L N g xi hd

theorem curve_infinity_section_subset : U01 ≤ U1 := by
  rw [curve_actual_open_intersection]
  exact inf_le_right

set_option backward.isDefEq.respectTransparency false in
theorem curve_infinity_section_restriction :
    (Xc).presheaf.map (homOfLE (curve_infinity_section_subset L N g xi hd)).op ≫
        (e01).hom =
      (e1).hom ≫ CommRingCat.ofHom (infinityToAffineOverlap L N g xi hd) := by
  let a := CommRingCat.ofHom (infinityToAffineOverlap L N g xi hd)
  have h : i01 = Spec.map a ≫ i1 := by
    rw [curve_overlap_glue,curve_common_overlap_spec_map]
  letI : IsOpenImmersion (Spec.map a) := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (infinityToAffineOverlap L N g xi hd)))
    rw [← curve_common_overlap_spec_map]
    infer_instance
  exact affine_open_sections_restriction_of_comp_eq a i1 i01 h
    (curve_infinity_section_subset L N g xi hd)

local instance section0Algebra : Algebra L S0 :=
  transportedSectionAlgebra L e0
local instance section1Algebra : Algebra L S1 :=
  transportedSectionAlgebra L e1
local instance section01Algebra : Algebra L S01 :=
  transportedSectionAlgebra L e01

def curveAffineSectionLinearEquiv : S0 ≃ₗ[L] A0 :=
  transportedSectionLinearEquiv L e0
def curveInfinitySectionLinearEquiv : S1 ≃ₗ[L] A1 :=
  transportedSectionLinearEquiv L e1
def curveOverlapSectionLinearEquiv : S01 ≃ₗ[L] A :=
  transportedSectionLinearEquiv L e01

local notation "E0" => curveAffineSectionLinearEquiv L N g xi hd
local notation "E1" => curveInfinitySectionLinearEquiv L N g xi hd
local notation "E01" => curveOverlapSectionLinearEquiv L N g xi hd

def sheafAffineRestriction : S0 →ₗ[L] S01 :=
  (E01).symm.toLinearMap.comp ((actualAffineRestriction L N xi).comp (E0).toLinearMap)
def sheafInfinityRestriction : S1 →ₗ[L] S01 :=
  (E01).symm.toLinearMap.comp ((actualInfinityRestriction L N xi g hd).comp (E1).toLinearMap)

theorem sheaf_affine_restriction_is_actual (x : S0) :
    sheafAffineRestriction L N g xi hd x =
      (Xc).presheaf.map (homOfLE (affine_image_top_subset
        (affineOverlapInclusion L N xi) i0)).op x := by
  apply (E01).injective
  change (E01) ((E01).symm (actualAffineRestriction L N xi ((E0) x))) = _
  rw [LinearEquiv.apply_symm_apply]
  have h := curve_affine_section_restriction L N g xi hd
  have hh := congrArg (fun k : S0 ⟶ CommRingCat.of A => k x) h
  exact hh.symm

theorem sheaf_infinity_restriction_is_actual (x : S1) :
    sheafInfinityRestriction L N g xi hd x =
      (Xc).presheaf.map (homOfLE (curve_infinity_section_subset L N g xi hd)).op x := by
  apply (E01).injective
  change (E01) ((E01).symm (actualInfinityRestriction L N xi g hd ((E1) x))) = _
  rw [LinearEquiv.apply_symm_apply]
  have h := curve_infinity_section_restriction L N g xi hd
  have hh := congrArg (fun k : S1 ⟶ CommRingCat.of A => k x) h
  exact hh.symm

def sheafCechImage : Submodule L S01 :=
  LinearMap.range (sheafAffineRestriction L N g xi hd) ⊔
    LinearMap.range (sheafInfinityRestriction L N g xi hd)

def sheafCechGapProjection :
    S01 →ₗ[L] Finsupp.supported L L (cechLaurentGap g) :=
  (actualCechGapProjection L N xi g).comp (E01).toLinearMap

theorem sheaf_cech_gap_surjective :
    Function.Surjective (sheafCechGapProjection L N g xi hd) :=
  (actual_cech_gap_surjective L N xi g).comp (E01).surjective

theorem sheaf_cech_gap_kernel :
    LinearMap.ker (sheafCechGapProjection L N g xi hd) =
      sheafCechImage L N g xi hd := by
  ext x
  constructor
  · intro hx
    have h : (E01) x ∈ actualCechImage L N xi g hd := by
      rw [← actual_cech_gap_kernel]
      exact hx
    obtain ⟨a,⟨y,rfl⟩,b,⟨z,rfl⟩,he⟩ := Submodule.mem_sup.mp h
    apply Submodule.mem_sup.mpr
    let y' := (E0).symm y
    let z' := (E1).symm z
    refine ⟨sheafAffineRestriction L N g xi hd y',⟨y',rfl⟩,
      sheafInfinityRestriction L N g xi hd z',⟨z',rfl⟩,?_⟩
    apply (E01).injective
    rw [map_add]
    change (E01) ((E01).symm (actualAffineRestriction L N xi ((E0) y'))) +
      (E01) ((E01).symm (actualInfinityRestriction L N xi g hd ((E1) z'))) = (E01) x
    simp only [LinearEquiv.apply_symm_apply,y',z']
    exact he
  · intro hx
    obtain ⟨a,⟨y,rfl⟩,b,⟨z,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
    have h : (E01) x ∈ actualCechImage L N xi g hd := by
      rw [← he,map_add]
      change (E01) ((E01).symm (actualAffineRestriction L N xi ((E0) y))) +
        (E01) ((E01).symm (actualInfinityRestriction L N xi g hd ((E1) z))) ∈ _
      simp only [LinearEquiv.apply_symm_apply]
      exact Submodule.add_mem_sup ⟨(E0) y,rfl⟩ ⟨(E1) z,rfl⟩
    rw [← actual_cech_gap_kernel] at h
    exact h

set_option maxHeartbeats 10000000 in
def sheafCechCokernelEquiv :
    (S01 ⧸ sheafCechImage L N g xi hd) ≃ₗ[L] (Fin g →₀ L) := by
  have h := @cech_quotient_equiv_nonempty L S01
    (↥(Finsupp.supported L L (cechLaurentGap g)))
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (sheafCechImage L N g xi hd) (sheafCechGapProjection L N g xi hd)
    (sheaf_cech_gap_surjective L N g xi hd) (sheaf_cech_gap_kernel L N g xi hd)
  let e : (S01 ⧸ sheafCechImage L N g xi hd) ≃ₗ[L]
      ↥(Finsupp.supported L L (cechLaurentGap g)) := Classical.choice h
  exact e.trans ((cechGapSupportedEquiv L g).trans (cechGapIndexEquiv L g))

/-- Dimension of the actual two-open structure-sheaf Cech cokernel. -/
theorem sheaf_cech_cokernel_dimension :
    Module.finrank L (S01 ⧸ sheafCechImage L N g xi hd) = g := by
  calc
    Module.finrank L (S01 ⧸ sheafCechImage L N g xi hd) =
        Module.finrank L (Fin g →₀ L) := LinearEquiv.finrank_eq
          (sheafCechCokernelEquiv L N g xi hd)
    _ = g := by simp

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_infinity_section_restriction
#print axioms PaperIIClean.Manuscript.ToricGeometry.sheaf_affine_restriction_is_actual
#print axioms PaperIIClean.Manuscript.ToricGeometry.sheaf_infinity_restriction_is_actual
#print axioms PaperIIClean.Manuscript.ToricGeometry.sheaf_cech_gap_kernel
#print axioms PaperIIClean.Manuscript.ToricGeometry.sheaf_cech_cokernel_dimension


/-! Derived-cohomology comparison: apply Mathlib's actual
Mayer--Vietoris theorem to the additive structure sheaf and the
two affine opens. The affine vanishing theorem and natural
degree-zero section comparison are not asserted here. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Abelian
noncomputable section
universe uMV

variable (L : Type uMV) [Field L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "i0" => curveAffineChartInclusion L N g xi hd
local notation "i1" => curveInfinityChartInclusion L N g xi hd
local notation "i01" => affineOverlapInclusion L N xi ≫ i0
local notation "U0" => i0 ''ᵁ ⊤
local notation "U1" => i1 ''ᵁ ⊤
local notation "U01" => i01 ''ᵁ ⊤
local notation "Jc" => Opens.grothendieckTopology (Xc)

def curveMayerVietorisSquare : (Jc).MayerVietorisSquare :=
  Opens.mayerVietorisSquare'
    { X₁ := U01
      X₂ := U0
      X₃ := U1
      X₄ := ⊤
      f₁₂ := homOfLE (affine_image_top_subset (affineOverlapInclusion L N xi) i0)
      f₁₃ := homOfLE (curve_infinity_section_subset L N g xi hd)
      f₂₄ := homOfLE le_top
      f₃₄ := homOfLE le_top
      fac := Subsingleton.elim _ _ }
    (curve_actual_open_cover L N g xi hd).symm
    (curve_actual_open_intersection L N g xi hd)

def curveAdditiveStructureSheaf : Sheaf Jc AddCommGrpCat.{uMV} :=
  (sheafCompose Jc (forget₂ RingCat.{uMV} AddCommGrpCat.{uMV})).obj
    ((sheafCompose Jc (forget₂ CommRingCat.{uMV} RingCat.{uMV})).obj (Xc).sheaf)

-- Ext is supplied by the standard enough-injectives construction,
-- rather than an axiom or a postulated cohomology vector space.
local instance curveSheafHasExt :
    HasExt.{uMV} (Sheaf Jc AddCommGrpCat.{uMV}) :=
  hasExt_of_enoughInjectives _

def curveMayerVietorisSequence : ComposableArrows AddCommGrpCat.{uMV} 5 :=
  (curveMayerVietorisSquare L N g xi hd).sequence
    (curveAdditiveStructureSheaf L N g xi hd) 0 1 (by decide)

theorem curve_mayer_vietoris_exact :
    (curveMayerVietorisSequence L N g xi hd).Exact :=
  (curveMayerVietorisSquare L N g xi hd).sequence_exact
    (curveAdditiveStructureSheaf L N g xi hd) 0 1 (by decide)

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.curveMayerVietorisSquare
#print axioms PaperIIClean.Manuscript.ToricGeometry.curveAdditiveStructureSheaf
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_mayer_vietoris_exact


/-! Degree-zero cohomology is represented by the actual free
abelian sheaf on the Yoneda presheaf. The equivalence below is
constructed using the sheafification adjunction, the free abelian
group adjunction, and Yoneda, and is natural in the open set.
No cohomology-vanishing assertion is built into the equivalence. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Abelian
noncomputable section
universe uZero

section DegreeZero
variable {C : Type uZero} [Category.{uZero} C]
variable (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{uZero}]
variable [HasExt.{uZero} (Sheaf J AddCommGrpCat.{uZero})]
variable (F : Sheaf J AddCommGrpCat.{uZero})

abbrev freeYonedaPresheaf (U : C) : Cᵒᵖ ⥤ AddCommGrpCat.{uZero} :=
  yoneda.obj U ⋙ AddCommGrpCat.free

abbrev freeYonedaSheaf (U : C) : Sheaf J AddCommGrpCat.{uZero} :=
  (presheafToSheaf J AddCommGrpCat).obj (freeYonedaPresheaf U)

abbrev freeYonedaMap {U V : C} (r : U ⟶ V) :
    freeYonedaSheaf J U ⟶ freeYonedaSheaf J V :=
  (presheafToSheaf J AddCommGrpCat).map (Functor.whiskerRight (yoneda.map r) AddCommGrpCat.free)

/-- The composite of the two adjunctions and the Yoneda equivalence. -/
def freeYonedaSectionEquiv (U : C) :
    (freeYonedaSheaf J U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction J AddCommGrpCat).homEquiv _ F).trans
    (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv
      (yoneda.obj U) F.obj).trans yonedaEquiv)

def degreeZeroSectionEquiv (U : C) :
    F.H' 0 U ≃ F.obj.obj (op U) :=
  Ext.addEquiv₀.toEquiv.trans (freeYonedaSectionEquiv J F U)

set_option backward.isDefEq.respectTransparency false in
theorem free_yoneda_section_natural {U V : C} (r : U ⟶ V)
    (a : freeYonedaSheaf J V ⟶ F) :
    freeYonedaSectionEquiv J F U (freeYonedaMap J r ≫ a) =
      F.obj.map r.op (freeYonedaSectionEquiv J F V a) := by
  unfold freeYonedaSectionEquiv
  simp only [Equiv.trans_apply]
  change yonedaEquiv ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _
      ((sheafificationAdjunction J AddCommGrpCat).homEquiv _ _
        ((presheafToSheaf J AddCommGrpCat).map
          (Functor.whiskerRight (yoneda.map r) AddCommGrpCat.free) ≫ a))) = _
  rw [Adjunction.homEquiv_naturality_left]
  change yonedaEquiv ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _
    (((Functor.whiskeringRight Cᵒᵖ (Type uZero) AddCommGrpCat).obj
      AddCommGrpCat.free).map (yoneda.map r) ≫ _)) = _
  rw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ r).symm

set_option backward.isDefEq.respectTransparency false in
theorem degree_zero_section_natural {U V : C} (r : U ⟶ V)
    (x : F.H' 0 V) :
    degreeZeroSectionEquiv J F U ((F.cohomologyPresheaf 0).map r.op x) =
      F.obj.map r.op (degreeZeroSectionEquiv J F V x) := by
  change Ext (freeYonedaSheaf J V) F 0 at x
  change freeYonedaSectionEquiv J F U
    (Ext.addEquiv₀ ((Ext.mk₀ (freeYonedaMap J r)).comp x (zero_add 0))) =
    F.obj.map r.op (freeYonedaSectionEquiv J F V (Ext.addEquiv₀ x))
  have h : Ext.addEquiv₀ ((Ext.mk₀ (freeYonedaMap J r)).comp x (zero_add 0)) =
      freeYonedaMap J r ≫ Ext.addEquiv₀ x := by
    apply (Ext.mk₀_bijective _ F).1
    rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
  exact (congrArg (freeYonedaSectionEquiv J F U) h).trans
    (free_yoneda_section_natural J F r (Ext.addEquiv₀ x))

end DegreeZero

/-! Extract the exactness and surjectivity conclusions from the actual
Mayer--Vietoris sequence. Affine vanishing is deliberately an explicit
unproved mathematical obligation here; the theorem does not claim it. -/
section Derived
variable (L : Type uZero) [Field L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (PaperIIClean.Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "Jc" => Opens.grothendieckTopology (Xc)
local notation "F" => curveAdditiveStructureSheaf L N g xi hd
local notation "S" => curveMayerVietorisSquare L N g xi hd
local instance derivedHasExt : HasExt.{uZero} (Sheaf Jc AddCommGrpCat.{uZero}) :=
  hasExt_of_enoughInjectives _

theorem curve_mayer_vietoris_boundary_exact :
    Function.Exact ((S).fromBiprod F 0) ((S).δ F 0 1 (by decide)) := by
  have h := curve_mayer_vietoris_exact L N g xi hd
  have h' := h.exact' 1 2 3
  exact (ShortComplex.ab_exact_iff_function_exact _).mp h'

theorem curve_mayer_vietoris_next_exact :
    Function.Exact ((S).δ F 0 1 (by decide)) ((S).toBiprod F 1) := by
  have h := curve_mayer_vietoris_exact L N g xi hd
  have h' := h.exact' 2 3 4
  exact (ShortComplex.ab_exact_iff_function_exact _).mp h'

/-- Surjectivity is the actual consequence of vanishing on the two
affine opens. This hypothesis remains to be proved in the intended
geometry, rather than assumed as a new global axiom. -/
theorem curve_boundary_surjective_of_affine_vanishing
    (h0 : Subsingleton ((F).H' 1 (S).X₂))
    (h1 : Subsingleton ((F).H' 1 (S).X₃)) :
    Function.Surjective ((S).δ F 0 1 (by decide)) := by
  intro y
  apply (curve_mayer_vietoris_next_exact L N g xi hd y).1
  letI := h0
  letI := h1
  have ha : ((F).cohomologyPresheaf 1).map (S).f₂₄.op y = 0 :=
    Subsingleton.elim _ _
  have hb : ((F).cohomologyPresheaf 1).map (S).f₃₄.op y = 0 :=
    Subsingleton.elim _ _
  calc
    (S).toBiprod F 1 y =
      (AddCommGrpCat.biprodIsoProd _ _).inv
        ⟨((F).cohomologyPresheaf 1).map (S).f₂₄.op y,
          ((F).cohomologyPresheaf 1).map (S).f₃₄.op y⟩ :=
      GrothendieckTopology.MayerVietorisSquare.toBiprod_apply (S) (F) y
    _ = 0 := by
      rw [ha,hb]
      exact map_zero _

end Derived
end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.degreeZeroSectionEquiv
#print axioms PaperIIClean.Manuscript.ToricGeometry.degree_zero_section_natural
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_mayer_vietoris_boundary_exact
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_boundary_surjective_of_affine_vanishing

/-! Old-denominator morphism on the actual Dickson affine curves.
For p=2k+1, the map U ↦ U^p has quotient coordinates
Z' = D_p(Z), W' = (1+sum_{j=1}^k D_j(Z)) W.
This constructs the affine scheme morphism required by the old/new
Jacobian construction, without asserting a Picard or isogeny result. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable (L : Type*) [Field L]

def oldMultiplier : ℕ → Polynomial L
  | 0 => 1
  | k+1 => oldMultiplier k + Module26.D L (k+1)

theorem old_multiplier_eval (u : L) (hu : u ≠ 0) (k : ℕ) :
    u^k * (u-1) * (oldMultiplier L k).eval (u+u⁻¹) =
      u^(2*k+1)-1 := by
  induction k with
  | zero => simp [oldMultiplier]
  | succ k ih =>
    have haux : u^(k+1) * (u-1) *
        (u^(k+1)+(u⁻¹)^(k+1)) =
      (u-1)*(u^(2*(k+1))+1) := by
      rw [inv_pow, show 2*(k+1) = (k+1)+(k+1) by omega, pow_add]
      field_simp [pow_ne_zero (k+1) hu]
      <;> ring
    simp only [oldMultiplier,Polynomial.eval_add,Module26.D_eval u hu]
    calc
      u^(k+1)*(u-1)*((oldMultiplier L k).eval (u+u⁻¹) +
          (u^(k+1)+(u⁻¹)^(k+1))) =
        u*(u^k*(u-1)*(oldMultiplier L k).eval (u+u⁻¹)) +
          u^(k+1)*(u-1)*(u^(k+1)+(u⁻¹)^(k+1)) := by
            rw [pow_succ u k]
            ring
      _ = u^(2*(k+1)+1)-1 := by
        rw [ih,haux,show 2*(k+1) = (2*k+1)+1 by omega,
          pow_succ u ((2*k+1)+1),pow_succ u (2*k+1)]
        ring

theorem old_multiplier_square_eval (u : L) (hu : u ≠ 0) (k : ℕ) :
    (Module26.D L (2*k+1)).eval (u+u⁻¹)-2 =
      (u+u⁻¹-2)*((oldMultiplier L k).eval (u+u⁻¹))^2 := by
  have h := old_multiplier_eval L u hu k
  have hD : (Module26.D L (2*k+1)).eval (u+u⁻¹)-2 =
      (u^(2*k+1)-1)^2/u^(2*k+1) := by
    rw [Module26.D_eval u hu,inv_pow]
    field_simp [pow_ne_zero (2*k+1) hu]
    <;> ring
  rw [hD,← h,show 2*k+1=k+k+1 by omega,pow_succ u (k+k),pow_add u k k]
  field_simp [hu,pow_ne_zero k hu]
  <;> ring

theorem every_dickson_coordinate [IsAlgClosed L] (z : L) :
    ∃ u : L, u ≠ 0 ∧ u+u⁻¹=z := by
  let q : Polynomial L := X^2-C z*X+1
  have hd : q.degree = 2 := by
    unfold q
    compute_degree!
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root q (by rw [hd]; norm_num)
  change q.eval u = 0 at hu
  have he : u^2-z*u+1=0 := by simpa [q] using hu
  have hn : u ≠ 0 := by
    intro h
    rw [h] at he
    simpa using he
  refine ⟨u,hn,?_⟩
  apply (mul_right_cancel₀ hn)
  calc
    (u+u⁻¹)*u = u^2+1 := by rw [add_mul,inv_mul_cancel₀ hn]; ring
    _ = z*u := by linear_combination he

theorem dickson_comp_closed [IsAlgClosed L] [Infinite L] (m n : ℕ) :
    (Module26.D L m).comp (Module26.D L n) = Module26.D L (m*n) := by
  apply Polynomial.funext
  intro z
  obtain ⟨u,hu,rfl⟩ := every_dickson_coordinate L z
  rw [Polynomial.eval_comp,Module26.D_eval u hu n,inv_pow,
    Module26.D_eval (u^n) (pow_ne_zero n hu) m,Module26.D_eval u hu (m*n)]
  rw [← inv_pow,← pow_mul,← pow_mul,Nat.mul_comm n m]

theorem old_multiplier_square_closed [IsAlgClosed L] [Infinite L] (k : ℕ) :
    Module26.D L (2*k+1)-C 2 =
      (X-C 2)*(oldMultiplier L k)^2 := by
  apply Polynomial.funext
  intro z
  obtain ⟨u,hu,rfl⟩ := every_dickson_coordinate L z
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_pow]
  exact old_multiplier_square_eval L u hu k

theorem old_dickson_map {E : Type*} [Field E] (f : L →+* E) (n : ℕ) :
    (Module26.D L n).map f = Module26.D E n := by
  unfold Module26.D
  rw [Polynomial.map_map,RingHom.ext_int (f.comp (Int.castRingHom L)) (Int.castRingHom E)]

theorem old_multiplier_map {E : Type*} [Field E] (f : L →+* E) (k : ℕ) :
    (oldMultiplier L k).map f = oldMultiplier E k := by
  induction k with
  | zero => simp [oldMultiplier]
  | succ k ih => simp only [oldMultiplier,Polynomial.map_add,ih,old_dickson_map L f]

theorem old_dickson_comp [CharZero L] (m n : ℕ) :
    (Module26.D L m).comp (Module26.D L n) = Module26.D L (m*n) := by
  let E := AlgebraicClosure L
  apply Polynomial.map_injective (algebraMap L E) (algebraMap L E).injective
  rw [Polynomial.map_comp,old_dickson_map,old_dickson_map,old_dickson_map]
  exact dickson_comp_closed E m n

theorem old_multiplier_square [CharZero L] (k : ℕ) :
    Module26.D L (2*k+1)-C 2 = (X-C 2)*(oldMultiplier L k)^2 := by
  let E := AlgebraicClosure L
  apply Polynomial.map_injective (algebraMap L E) (algebraMap L E).injective
  simp only [Polynomial.map_sub,Polynomial.map_C,map_ofNat,Polynomial.map_X,
    Polynomial.map_mul,Polynomial.map_pow,old_dickson_map,old_multiplier_map]
  have htwo : (Polynomial.map (algebraMap L E) (2 : Polynomial L)) = (C 2 : Polynomial E) := by
    rw [Polynomial.map_ofNat]
    exact (map_natCast (C : E →+* Polynomial E) 2).symm
  rw [htwo]
  exact old_multiplier_square_closed E k

variable [CharZero L]

theorem old_branch_comp (n k : ℕ) (xi : ℚ) :
    (Module42.manuscriptBranch L n xi).comp (Module26.D L (2*k+1)) =
      (oldMultiplier L k)^2 * Module42.manuscriptBranch L (n*(2*k+1)) xi := by
  unfold Module42.manuscriptBranch
  rw [Polynomial.mul_comp,Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,
    Polynomial.sub_comp,Polynomial.add_comp,Polynomial.C_comp,Polynomial.C_comp,
    old_dickson_comp,old_multiplier_square]
  ring

def oldAffineBaseMap (n k : ℕ) (xi : ℚ) : Polynomial L →+* (affineCoordinateRing L (n*(2*k+1)) xi) :=
  (algebraMap (Polynomial L) ((affineCoordinateRing L (n*(2*k+1)) xi))).comp
    (Polynomial.compRingHom (Module26.D L (2*k+1)))

def oldAffineRoot (n k : ℕ) (xi : ℚ) : (affineCoordinateRing L (n*(2*k+1)) xi) :=
  algebraMap (Polynomial L) ((affineCoordinateRing L (n*(2*k+1)) xi)) (oldMultiplier L k) *
    AdjoinRoot.root (branchEquation L (n*(2*k+1)) xi)

theorem old_affine_root_relation (n k : ℕ) (xi : ℚ) :
    (oldAffineRoot L n k xi)^2 =
      oldAffineBaseMap L n k xi (Module42.manuscriptBranch L n xi) := by
  unfold oldAffineRoot oldAffineBaseMap
  rw [mul_pow,affine_branch_relation]
  simp only [RingHom.comp_apply,Polynomial.coe_compRingHom_apply,
    old_branch_comp,map_mul,map_pow]

/-- The actual old-denominator morphism on affine Dickson models. -/
def oldAffineRingMap (n k : ℕ) (xi : ℚ) : (affineCoordinateRing L n xi) →+* (affineCoordinateRing L (n*(2*k+1)) xi) :=
  AdjoinRoot.lift (oldAffineBaseMap L n k xi) (oldAffineRoot L n k xi) (by
    change (X^2 - C (Module42.manuscriptBranch L n xi)).eval₂
      (oldAffineBaseMap L n k xi) (oldAffineRoot L n k xi) = 0
    simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    exact sub_eq_zero.mpr (old_affine_root_relation L n k xi))

set_option backward.isDefEq.respectTransparency false in
theorem old_affine_ring_map_coordinates (n k : ℕ) (xi : ℚ) :
    oldAffineRingMap L n k xi (affineBaseCoordinate L n xi) =
      algebraMap (Polynomial L) ((affineCoordinateRing L (n*(2*k+1)) xi)) (Module26.D L (2*k+1)) ∧
    oldAffineRingMap L n k xi (AdjoinRoot.root (branchEquation L n xi)) =
      oldAffineRoot L n k xi := by
  constructor
  · change oldAffineRingMap L n k xi (AdjoinRoot.of (branchEquation L n xi) X) = _
    rw [oldAffineRingMap, AdjoinRoot.lift_of]
    change algebraMap (Polynomial L) (affineCoordinateRing L (n*(2*k+1)) xi)
      (X.comp (Module26.D L (2*k+1))) = _
    rw [Polynomial.X_comp]
  · rw [oldAffineRingMap, AdjoinRoot.lift_root]

def oldAffineCurveMap (n k : ℕ) (xi : ℚ) :
    Spec (CommRingCat.of ((affineCoordinateRing L (n*(2*k+1)) xi))) ⟶ Spec (CommRingCat.of ((affineCoordinateRing L n xi))) :=
  Spec.map (CommRingCat.ofHom (oldAffineRingMap L n k xi))

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.old_multiplier_eval
#print axioms PaperIIClean.Manuscript.ToricGeometry.old_multiplier_square
#print axioms PaperIIClean.Manuscript.ToricGeometry.old_dickson_comp
#print axioms PaperIIClean.Manuscript.ToricGeometry.old_branch_comp
#print axioms PaperIIClean.Manuscript.ToricGeometry.old_affine_ring_map_coordinates
#print axioms PaperIIClean.Manuscript.ToricGeometry.oldAffineCurveMap


/-! The additive degree-zero comparison and the image of the actual
Mayer--Vietoris boundary. This is a comparison of the genuine
Ext-defined cohomology with the computed structure-sheaf sections,
not a new definition of geometric cohomology. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Abelian
open AlgebraicGeometry Polynomial
noncomputable section
universe uComparison

section DegreeZeroAdditive
variable {C : Type uComparison} [Category.{uComparison} C]
variable (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{uComparison}]
variable [HasExt.{uComparison} (Sheaf J AddCommGrpCat.{uComparison})]
variable (F : Sheaf J AddCommGrpCat.{uComparison})

/-- Evaluation of the free Yoneda presheaf at the identity generator. -/
def freeYonedaEvaluation (U : C) (a : freeYonedaPresheaf U ⟶ F.obj) :
    F.obj.obj (op U) :=
  yonedaEquiv ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv (yoneda.obj U) F.obj a)

set_option backward.isDefEq.respectTransparency false in
theorem free_yoneda_evaluation_apply (U : C) (a : freeYonedaPresheaf U ⟶ F.obj) :
    freeYonedaEvaluation J F U a =
      a.app (op U) (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).unit.app
        (yoneda.obj U)).app (op U) (𝟙 U)) := by
  simp only [freeYonedaEvaluation, yonedaEquiv_apply, Adjunction.homEquiv_unit]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem free_yoneda_evaluation_add (U : C)
    (a b : freeYonedaPresheaf U ⟶ F.obj) :
    freeYonedaEvaluation J F U (a+b) =
      freeYonedaEvaluation J F U a + freeYonedaEvaluation J F U b := by
  rw [free_yoneda_evaluation_apply,free_yoneda_evaluation_apply,free_yoneda_evaluation_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
def freeYonedaSectionAddEquiv (U : C) :
    (freeYonedaSheaf J U ⟶ F) ≃+ F.obj.obj (op U) where
  toEquiv := freeYonedaSectionEquiv J F U
  map_add' a b := by
    let A := sheafificationAdjunction J AddCommGrpCat
    change freeYonedaEvaluation J F U (A.homEquiv (freeYonedaPresheaf U) F (a+b)) =
      freeYonedaEvaluation J F U (A.homEquiv (freeYonedaPresheaf U) F a) +
      freeYonedaEvaluation J F U (A.homEquiv (freeYonedaPresheaf U) F b)
    exact (congrArg (freeYonedaEvaluation J F U)
      (A.homAddEquiv_add (freeYonedaPresheaf U) F a b)).trans
      (free_yoneda_evaluation_add J F U _ _)

def degreeZeroSectionAddEquiv (U : C) :
    F.H' 0 U ≃+ F.obj.obj (op U) :=
  Ext.addEquiv₀.trans (freeYonedaSectionAddEquiv J F U)

theorem degree_zero_additive_natural {U V : C} (r : U ⟶ V)
    (x : F.H' 0 V) :
    degreeZeroSectionAddEquiv J F U ((F.cohomologyPresheaf 0).map r.op x) =
      F.obj.map r.op (degreeZeroSectionAddEquiv J F V x) :=
  degree_zero_section_natural J F r x

end DegreeZeroAdditive

variable (L : Type uComparison) [Field L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "Jc" => Opens.grothendieckTopology (Xc)
local notation "F" => curveAdditiveStructureSheaf L N g xi hd
local notation "S" => curveMayerVietorisSquare L N g xi hd
local notation "i0" => curveAffineChartInclusion L N g xi hd
local notation "i1" => curveInfinityChartInclusion L N g xi hd
local notation "i01" => affineOverlapInclusion L N xi ≫ i0
local notation "U0" => i0 ''ᵁ ⊤
local notation "U1" => i1 ''ᵁ ⊤
local notation "U01" => i01 ''ᵁ ⊤
local notation "R0" => Γ(Xc,U0)
local notation "R1" => Γ(Xc,U1)
local notation "R01" => Γ(Xc,U01)
local instance comparisonHasExt : HasExt.{uComparison} (Sheaf Jc AddCommGrpCat.{uComparison}) :=
  hasExt_of_enoughInjectives _
local instance comparisonSection0Algebra : Algebra L R0 :=
  transportedSectionAlgebra L (curveAffineSectionIso L N g xi hd)
local instance comparisonSection1Algebra : Algebra L R1 :=
  transportedSectionAlgebra L (curveInfinitySectionIso L N g xi hd)
local instance comparisonSection01Algebra : Algebra L R01 :=
  transportedSectionAlgebra L (curveOverlapSectionIso L N g xi hd)
local notation "E0" => degreeZeroSectionAddEquiv Jc F U0
local notation "E1" => degreeZeroSectionAddEquiv Jc F U1
local notation "E01" => degreeZeroSectionAddEquiv Jc F U01
local notation "d" => GrothendieckTopology.MayerVietorisSquare.δ S F 0 1 (by decide)

/-- The actual connecting homomorphism on overlap sections. -/
def curveSectionBoundary : R01 →+ (F).H' 1 (S).X₄ :=
  (d).hom.comp (E01).symm.toAddMonoidHom

theorem curve_section_boundary_surjective
    (h0 : Subsingleton ((F).H' 1 (S).X₂))
    (h1 : Subsingleton ((F).H' 1 (S).X₃)) :
    Function.Surjective (curveSectionBoundary L N g xi hd) :=
  (curve_boundary_surjective_of_affine_vanishing L N g xi hd h0 h1).comp
    (E01).symm.surjective

set_option backward.isDefEq.respectTransparency false in
/-- The transported degree-zero differential is precisely the
difference of the two actual structure-sheaf restrictions. -/
theorem curve_degree_zero_differential
    (x : (F).H' 0 (S).X₂) (y : (F).H' 0 (S).X₃) :
    (E01) ((S).fromBiprod F 0 ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨x,y⟩)) =
      sheafAffineRestriction L N g xi hd ((E0) x) -
      sheafInfinityRestriction L N g xi hd ((E1) y) := by
  have h := GrothendieckTopology.MayerVietorisSquare.fromBiprod_biprodIsoProd_inv_apply
    (S) (F) x y
  have ha : (E01) (((F).cohomologyPresheaf 0).map (S).f₁₂.op x) =
      sheafAffineRestriction L N g xi hd ((E0) x) := by
    calc
      _ = (F).obj.map (S).f₁₂.op ((E0) x) :=
        degree_zero_additive_natural Jc F (S).f₁₂ x
      _ = _ := (sheaf_affine_restriction_is_actual L N g xi hd ((E0) x)).symm
  have hb : (E01) (((F).cohomologyPresheaf 0).map (S).f₁₃.op y) =
      sheafInfinityRestriction L N g xi hd ((E1) y) := by
    calc
      _ = (F).obj.map (S).f₁₃.op ((E1) y) :=
        degree_zero_additive_natural Jc F (S).f₁₃ y
      _ = _ := (sheaf_infinity_restriction_is_actual L N g xi hd ((E1) y)).symm
  calc
    _ = (E01) (((F).cohomologyPresheaf 0).map (S).f₁₂.op x -
      ((F).cohomologyPresheaf 0).map (S).f₁₃.op y) :=
        congrArg (fun w : (F).H' 0 U01 => (E01) w) h
    _ = _ := (map_sub (E01) _ _).trans (congrArg₂ (· - ·) ha hb)

set_option backward.isDefEq.respectTransparency false in
theorem curve_section_boundary_kernel :
    (curveSectionBoundary L N g xi hd).ker =
      (sheafCechImage L N g xi hd).toAddSubgroup := by
  ext x
  change curveSectionBoundary L N g xi hd x = 0 ↔ x ∈ sheafCechImage L N g xi hd
  have h := curve_mayer_vietoris_boundary_exact L N g xi hd ((E01).symm x)
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := h.1 hx
    obtain ⟨⟨b,c⟩,rfl⟩ :=
      (AddCommGrpCat.biprodIsoProd _ _).symm.addCommGroupIsoToAddEquiv.surjective a
    have ha' : (S).fromBiprod F 0 ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨b,c⟩) =
        (E01).symm x := ha
    have he : sheafAffineRestriction L N g xi hd ((E0) b) -
        sheafInfinityRestriction L N g xi hd ((E1) c) = x :=
      (curve_degree_zero_differential L N g xi hd b c).symm.trans
        ((congrArg (fun w : (F).H' 0 U01 => (E01) w) ha').trans
          ((E01).apply_symm_apply x))
    apply Submodule.mem_sup.mpr
    refine ⟨sheafAffineRestriction L N g xi hd ((E0) b),⟨_,rfl⟩,
      sheafInfinityRestriction L N g xi hd (-((E1) c)),⟨_,rfl⟩,?_⟩
    rw [map_neg,← sub_eq_add_neg]
    exact he
  · intro hx
    obtain ⟨a,⟨b,rfl⟩,c,⟨e,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
    apply h.2
    refine ⟨(AddCommGrpCat.biprodIsoProd _ _).inv
      ⟨(E0).symm b,(E1).symm (-e)⟩,?_⟩
    apply (E01).injective
    calc
      _ = sheafAffineRestriction L N g xi hd ((E0) ((E0).symm b)) -
          sheafInfinityRestriction L N g xi hd ((E1) ((E1).symm (-e))) :=
        curve_degree_zero_differential L N g xi hd _ _
      _ = x := by
        rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,map_neg,sub_neg_eq_add]
        exact he
      _ = (E01) ((E01).symm x) := ((E01).apply_symm_apply x).symm

/-- Conditional derived comparison; the two affine vanishing
hypotheses are exposed and are not established by this declaration. -/
def curveCechDerivedAddEquiv
    (h0 : Subsingleton ((F).H' 1 (S).X₂))
    (h1 : Subsingleton ((F).H' 1 (S).X₃)) :
    R01 ⧸ (sheafCechImage L N g xi hd).toAddSubgroup ≃+ (F).H' 1 (S).X₄ :=
  (QuotientAddGroup.quotientAddEquivOfEq (curve_section_boundary_kernel L N g xi hd).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (curve_section_boundary_surjective L N g xi hd h0 h1))

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.degreeZeroSectionAddEquiv
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_degree_zero_differential
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_section_boundary_kernel
#print axioms PaperIIClean.Manuscript.ToricGeometry.curveCechDerivedAddEquiv

/-! The denominator-clearing proof for a finite principal cover.
The coefficients live in the actual fraction field. The conclusion
is that a degree-one cocycle is a coboundary, with each primitive
having a denominator that is a power of its own chart coordinate.
The comparison of arbitrary Ext classes with such cocycles remains
a separate geometric obligation. -/
namespace PaperIIClean.Manuscript.AffineVanishing
open scoped BigOperators
noncomputable section

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable {I : Type*} [Fintype I]

theorem principal_cover_power_partition (f : I → R)
    (hf : Ideal.span (Set.range f) = ⊤) (m : ℕ) :
    ∃ a : I → R, ∑ i, a i * f i ^ m = 1 := by
  have h := Ideal.span_pow_eq_top (Set.range f) hf m
  have he : (fun x : R => x^m) '' Set.range f =
      Set.range (fun i => f i ^ m) := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨f i,⟨i,rfl⟩,rfl⟩
  rw [he] at h
  exact Ideal.mem_span_range_iff_exists_fun.mp
    (show (1 : R) ∈ Ideal.span (Set.range (fun i => f i ^ m)) by rw [h]; trivial)

theorem principal_cocycle_common_exponent (f : I → R) (c : I → I → K)
    (hc : ∀ i j, ∃ (m : ℕ) (a : R),
      c i j * algebraMap R K (f i * f j)^m = algebraMap R K a) :
    ∃ (m : ℕ) (a : I → I → R), ∀ i j,
      c i j * algebraMap R K (f i * f j)^m = algebraMap R K (a i j) := by
  classical
  choose n a ha using hc
  let m := Finset.univ.sup (fun t : I × I => n t.1 t.2)
  have hm (i j : I) : n i j ≤ m := Finset.le_sup (f := fun t : I × I => n t.1 t.2)
    (Finset.mem_univ (i,j))
  refine ⟨m,fun i j => a i j * (f i * f j)^(m-n i j),?_⟩
  intro i j
  have he : m = n i j + (m-n i j) := (Nat.add_sub_of_le (hm i j)).symm
  calc
    c i j * algebraMap R K (f i * f j)^m =
      c i j * (algebraMap R K (f i * f j)^(n i j) *
        algebraMap R K (f i * f j)^(m-n i j)) := by
          conv_lhs => rw [he,pow_add]
    _ = algebraMap R K (a i j * (f i * f j)^(m-n i j)) := by
      rw [← mul_assoc, ha]
      simp only [map_mul, map_pow]

theorem principal_cocycle_split_uniform (f : I → R)
    (hf : Ideal.span (Set.range f) = ⊤) (c : I → I → K)
    (hc : ∀ i j k, c i j + c j k = c i k)
    (m : ℕ) (d : I → I → R)
    (hd : ∀ i j, c i j * algebraMap R K (f i * f j)^m = algebraMap R K (d i j)) :
    ∃ (b : I → K) (a : I → R),
      (∀ i, b i * algebraMap R K (f i)^m = algebraMap R K (a i)) ∧
      (∀ i j, b j-b i = c i j) := by
  classical
  obtain ⟨w,hw⟩ := principal_cover_power_partition f hf m
  let q : I → K := fun j => algebraMap R K (w j * f j ^ m)
  have hq : ∑ j, q j = 1 := by
    change ∑ j, algebraMap R K (w j * f j ^ m) = 1
    rw [← map_sum,hw,map_one]
  let b : I → K := fun i => ∑ j, q j * c j i
  refine ⟨b,fun i => ∑ j, w j * d j i,?_,?_⟩
  · intro i
    change (∑ j, q j * c j i) * algebraMap R K (f i)^m =
      algebraMap R K (∑ j, w j * d j i)
    rw [Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h := hd j i
    rw [map_mul,mul_pow] at h
    calc
      q j * c j i * algebraMap R K (f i)^m =
        algebraMap R K (w j) *
          (c j i * (algebraMap R K (f j)^m * algebraMap R K (f i)^m)) := by
            dsimp [q]
            rw [map_mul,map_pow]
            ring
      _ = algebraMap R K (w j * d j i) := by rw [h,map_mul]
  · intro i j
    change (∑ k, q k * c k j) - (∑ k, q k * c k i) = c i j
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ k, (q k * c k j - q k * c k i)) =
          ∑ k, q k * c i j := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← hc k i j]
        ring
      _ = c i j := by rw [← Finset.sum_mul,hq,one_mul]

theorem principal_cocycle_split (f : I → R)
    (hf : Ideal.span (Set.range f) = ⊤) (c : I → I → K)
    (hc : ∀ i j k, c i j + c j k = c i k)
    (hden : ∀ i j, ∃ (m : ℕ) (a : R),
      c i j * algebraMap R K (f i * f j)^m = algebraMap R K a) :
    ∃ (m : ℕ) (b : I → K) (a : I → R),
      (∀ i, b i * algebraMap R K (f i)^m = algebraMap R K (a i)) ∧
      (∀ i j, b j-b i = c i j) := by
  obtain ⟨m,d,hd⟩ := principal_cocycle_common_exponent f c hden
  obtain ⟨b,a,ha,hb⟩ := principal_cocycle_split_uniform f hf c hc m d hd
  exact ⟨m,b,a,ha,hb⟩

end
end PaperIIClean.Manuscript.AffineVanishing
#print axioms PaperIIClean.Manuscript.AffineVanishing.principal_cover_power_partition
#print axioms PaperIIClean.Manuscript.AffineVanishing.principal_cocycle_common_exponent
#print axioms PaperIIClean.Manuscript.AffineVanishing.principal_cocycle_split

/-! Globalization by the actual rational-map and valuative machinery.
Every stalk being a valuation ring is an explicit hypothesis to be
established for the smooth integral curve; it is not a claimed
consequence of smoothness alone. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Polynomial
noncomputable section
universe uExtend

section Extension
variable {X Y S : Scheme.{uExtend}} [IsIntegral X]
variable (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]

set_option backward.isDefEq.respectTransparency false in
theorem partial_map_generic_from_stalk (f : X.PartialMap Y) {x : X} (hx : x ∈ f.domain) :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      f.fromSpecStalkOfMem hx = f.fromFunctionField := by
  have hg : genericPoint X ∈ f.domain :=
    (genericPoint_specializes x).mem_open f.domain.2 hx
  have hh : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      f.domain.fromSpecStalkOfMem x hx = f.domain.fromSpecStalkOfMem (genericPoint X) hg := by
    apply (cancel_mono f.domain.ι).mp
    simp [Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  change Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      (f.domain.fromSpecStalkOfMem x hx ≫ f.hom) =
    f.domain.fromSpecStalkOfMem (genericPoint X) hg ≫ f.hom
  rw [← Category.assoc,hh]

set_option backward.isDefEq.respectTransparency false in
theorem function_field_map_extends_to_stalk
    (f : Spec X.functionField ⟶ Y)
    (hf : f ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    ∃ l : Spec (X.presheaf.stalk x) ⟶ Y,
      Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l = f ∧
      l ≫ sY = X.fromSpecStalk x ≫ sX := by
  let T : ValuativeCommSq sY :=
    { R := X.presheaf.stalk x
      K := X.functionField
      i₁ := f
      i₂ := X.fromSpecStalk x ≫ sX
      commSq := ⟨by
        change f ≫ sY = Spec.map (X.presheaf.stalkSpecializes
          (genericPoint_specializes x)) ≫ (X.fromSpecStalk x ≫ sX)
        rw [← Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
        exact hf⟩ }
  have hp : IsProper sY := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  have hc : ValuativeCriterion sY := hp.1.1.1
  obtain ⟨⟨l,hl,hr⟩⟩ := (ValuativeCriterion.existence hc T).exists_lift
  exact ⟨l,hl,hr⟩

set_option backward.isDefEq.respectTransparency false in
theorem rational_map_domain_top_of_valuation_stalks
    (f : X.RationalMap Y)
    (hf : f.fromFunctionField ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (hv : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    f.domain = ⊤ := by
  apply le_antisymm le_top
  intro x _
  letI := hv x
  obtain ⟨l,hl,hr⟩ := function_field_map_extends_to_stalk sX sY f.fromFunctionField hf x
  let a := Scheme.PartialMap.ofFromSpecStalk sX sY l hr
  have hx : x ∈ a.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY l hr
  apply Scheme.RationalMap.mem_domain.mpr
  refine ⟨a,hx,?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap,← partial_map_generic_from_stalk a hx,
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
  exact hl

set_option backward.isDefEq.respectTransparency false in
/-- A global morphism constructed from the given rational map.
The valuation-stalk hypothesis is explicit. -/
def globalizeRationalMap [Y.IsSeparated] (f : X.RationalMap Y)
    (hf : f.fromFunctionField ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (hv : ∀ x : X, ValuationRing (X.presheaf.stalk x)) : X ⟶ Y :=
  X.topIso.inv ≫ (X.isoOfEq (rational_map_domain_top_of_valuation_stalks sX sY f hf hv).symm).hom ≫
    f.toPartialMap.hom

end Extension

variable (L : Type uExtend) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
local notation "Xn" => gluedQuotientCurve L (n*(2*k+1)) g xi hd
local notation "Yn" => gluedQuotientCurve L n h xi he
local notation "inw" => curveAffineChartInclusion L (n*(2*k+1)) g xi hd
local notation "iol" => curveAffineChartInclusion L n h xi he

/-- The actual affine old-denominator map defines a rational map
of the two glued curves, on the dense affine chart. -/
def oldDenominatorPartialMap (hdense : Dense ((inw ''ᵁ ⊤ : (Xn).Opens) : Set Xn)) :
    (Xn).PartialMap Yn :=
  { domain := inw ''ᵁ ⊤
    dense_domain := hdense
    hom := ((inw).isoImage ⊤).inv ≫ (Scheme.topIso _).hom ≫ oldAffineCurveMap L n k xi ≫ iol }

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.partial_map_generic_from_stalk
#print axioms PaperIIClean.Manuscript.ToricGeometry.function_field_map_extends_to_stalk
#print axioms PaperIIClean.Manuscript.ToricGeometry.rational_map_domain_top_of_valuation_stalks
#print axioms PaperIIClean.Manuscript.ToricGeometry.globalizeRationalMap
#print axioms PaperIIClean.Manuscript.ToricGeometry.oldDenominatorPartialMap



/-! Degree-one affine acyclicity: the Ext obstruction, the actual
section-lifting criterion, and the gluing of corrected local lifts.
The finite principal cover and its fraction-field identifications
must be instantiated on the affine charts before this proves their
acyclicity. None of these lemmas assumes affine cohomology vanishing. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
noncomputable section
universe uLift uLiftObj

section ExtLifts
variable {A : Type uLiftObj} [Category.{uLift} A] [Abelian A] [HasExt.{uLift} A]

/-- An Ext degree-one class is zero if maps into the cokernel of an
injective presentation all lift. This uses the actual Ext exact sequence. -/
theorem ext_one_zero_of_global_lifts (P : A) (S : ShortComplex A)
    (hS : S.ShortExact) [Injective S.X₂]
    (hl : Function.Surjective (fun b : P ⟶ S.X₂ => b ≫ S.g)) :
    Subsingleton (Ext.{uLift} P S.X₁ 1) := by
  apply subsingleton_of_forall_eq 0
  intro x
  have hx : x.comp (Ext.mk₀ S.f) (add_zero 1) = 0 :=
    Ext.eq_zero_of_injective _
  obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₁ P hS x hx
    (rfl : 0+1=1)
  obtain ⟨b,hb⟩ := hl (Ext.addEquiv₀ y)
  change b ≫ S.g = Ext.addEquiv₀ y at hb
  have hy' : y = (Ext.mk₀ b).comp (Ext.mk₀ S.g) (zero_add 0) := by
    rw [Ext.mk₀_comp_mk₀,hb,Ext.mk₀_addEquiv₀_apply]
  rw [hy', Ext.comp_assoc_of_second_deg_zero,
    ShortComplex.ShortExact.comp_extClass, Ext.comp_zero] at hy
  exact hy.symm

end ExtLifts

section SectionLifts
variable {C : Type uLift} [Category.{uLift} C]
variable (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{uLift}]
variable [HasExt.{uLift} (Sheaf J AddCommGrpCat.{uLift})]

set_option backward.isDefEq.respectTransparency false in
theorem free_yoneda_section_target_natural
    {F G : Sheaf J AddCommGrpCat.{uLift}} (q : F ⟶ G) (U : C)
    (b : freeYonedaSheaf J U ⟶ F) :
    freeYonedaSectionEquiv J G U (b ≫ q) =
      q.hom.app (op U) (freeYonedaSectionEquiv J F U b) := by
  unfold freeYonedaSectionEquiv
  simp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_right]
  change yonedaEquiv ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _
      (((sheafificationAdjunction J AddCommGrpCat).homEquiv _ _ b) ≫ q.hom)) = _
  rw [Adjunction.homEquiv_naturality_right]
  simp only [yonedaEquiv_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The genuine open-object cohomology in degree one vanishes if
sections of the cokernel of an injective presentation lift. -/
theorem sheaf_H_one_subsingleton_of_section_surjective
    (U : C) (S : ShortComplex (Sheaf J AddCommGrpCat.{uLift}))
    (hS : S.ShortExact) [Injective S.X₂]
    (hl : Function.Surjective (S.g.hom.app (op U))) :
    Subsingleton (S.X₁.H' 1 U) := by
  change Subsingleton (Ext (freeYonedaSheaf J U) S.X₁ 1)
  apply ext_one_zero_of_global_lifts (freeYonedaSheaf J U) S hS
  intro b
  obtain ⟨t,ht⟩ := hl (freeYonedaSectionEquiv J S.X₃ U b)
  refine ⟨(freeYonedaSectionEquiv J S.X₂ U).symm t,?_⟩
  apply (freeYonedaSectionEquiv J S.X₃ U).injective
  rw [free_yoneda_section_target_natural,Equiv.apply_symm_apply,ht]

end SectionLifts
end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.ext_one_zero_of_global_lifts
#print axioms PaperIIClean.Manuscript.ToricGeometry.free_yoneda_section_target_natural
#print axioms PaperIIClean.Manuscript.ToricGeometry.sheaf_H_one_subsingleton_of_section_surjective

namespace PaperIIClean.Manuscript.AffineVanishing
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopologicalSpace.Opens
noncomputable section
universe uGlue

section Gluing
variable {X : TopCat.{uGlue}} {F I Q : TopCat.Sheaf AddCommGrpCat.{uGlue} X}
variable (a : F ⟶ I) (q : I ⟶ Q)
variable {ι : Type uGlue} (U : ι → Opens X) (V : Opens X)
variable (inc : ∀ i, U i ⟶ V) (hcover : V ≤ iSup U)
include hcover

set_option backward.isDefEq.respectTransparency false in
/-- Correct local lifts by a split cocycle and glue using the
actual sheaf condition. The section differences are oriented j-i. -/
theorem glue_corrected_section_lifts
    (hzero : a ≫ q = 0) (s : Q.obj.obj (op V))
    (l : ∀ i, I.obj.obj (op (U i)))
    (b : ∀ i, F.obj.obj (op (U i)))
    (hl : ∀ i, q.hom.app (op (U i)) (l i) = Q.obj.map (inc i).op s)
    (hb : ∀ i j,
      I.obj.map (infLERight (U i) (U j)).op (l j) -
        I.obj.map (infLELeft (U i) (U j)).op (l i) =
      a.hom.app (op (U i ⊓ U j))
        (F.obj.map (infLERight (U i) (U j)).op (b j) -
          F.obj.map (infLELeft (U i) (U j)).op (b i))) :
    ∃ t : I.obj.obj (op V), q.hom.app (op V) t = s := by
  let t : ∀ i, I.obj.obj (op (U i)) :=
    fun i => l i - a.hom.app (op (U i)) (b i)
  have hcomp : TopCat.Presheaf.IsCompatible I.obj U t := by
    intro i j
    dsimp [t]
    rw [map_sub,map_sub,← NatTrans.naturality_apply,← NatTrans.naturality_apply]
    have h := hb i j
    rw [map_sub] at h
    apply sub_eq_zero.mp
    calc
      _ = -((I.obj.map (infLERight (U i) (U j)).op (l j) -
            I.obj.map (infLELeft (U i) (U j)).op (l i)) -
          (a.hom.app (op (U i ⊓ U j))
              (F.obj.map (infLERight (U i) (U j)).op (b j)) -
            a.hom.app (op (U i ⊓ U j))
              (F.obj.map (infLELeft (U i) (U j)).op (b i)))) := by abel
      _ = 0 := by rw [h,sub_self,neg_zero]
  obtain ⟨z,hz,_⟩ := I.existsUnique_gluing' U V inc hcover t hcomp
  refine ⟨z,?_⟩
  apply Q.eq_of_locally_eq' U V inc hcover
  intro i
  rw [← NatTrans.naturality_apply,hz i]
  dsimp [t]
  have hq : q.hom.app (op (U i)) (a.hom.app (op (U i)) (b i)) = 0 := by
    have h := congrArg (fun v : F ⟶ Q => v.hom.app (op (U i)) (b i)) hzero
    exact h
  rw [map_sub,hl i,hq,sub_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Denominator clearing produces actual local correction sections,
provided the chart localization identifications are supplied.
The assumptions concern only degree-zero sections and local lifts,
not derived vanishing. -/
theorem principal_cover_glue_section_lift
    {R K : Type uGlue} [CommRing R] [Field K] [Algebra R K] [Fintype ι]
    (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤)
    (e : ∀ i, F.obj.obj (op (U i)) →+ K)
    (eij : ∀ i j, F.obj.obj (op (U i ⊓ U j)) →+ K)
    (hinj : ∀ i j, Function.Injective (eij i j))
    (hleft : ∀ i j b, eij i j (F.obj.map (infLELeft (U i) (U j)).op b) = e i b)
    (hright : ∀ i j b, eij i j (F.obj.map (infLERight (U i) (U j)).op b) = e j b)
    (hlocal : ∀ i (m : ℕ) (v : K) (w : R),
      v * algebraMap R K (f i)^m = algebraMap R K w →
      ∃ b : F.obj.obj (op (U i)), e i b = v)
    (hzero : a ≫ q = 0) (s : Q.obj.obj (op V))
    (l : ∀ i, I.obj.obj (op (U i)))
    (hl : ∀ i, q.hom.app (op (U i)) (l i) = Q.obj.map (inc i).op s)
    (c : ∀ i j, F.obj.obj (op (U i ⊓ U j)))
    (hc : ∀ i j k, eij i j (c i j) + eij j k (c j k) = eij i k (c i k))
    (hd : ∀ i j, ∃ (m : ℕ) (w : R),
      eij i j (c i j) * algebraMap R K (f i * f j)^m = algebraMap R K w)
    (hdelta : ∀ i j,
      I.obj.map (infLERight (U i) (U j)).op (l j) -
        I.obj.map (infLELeft (U i) (U j)).op (l i) =
      a.hom.app (op (U i ⊓ U j)) (c i j)) :
    ∃ t : I.obj.obj (op V), q.hom.app (op V) t = s := by
  obtain ⟨m,v,w,hw,hv⟩ := principal_cocycle_split f
    hf (fun i j => eij i j (c i j)) hc hd
  have hb (i : ι) : ∃ b : F.obj.obj (op (U i)), e i b = v i :=
    hlocal i m (v i) (w i) (hw i)
  choose b hb using hb
  apply glue_corrected_section_lifts a q U V inc hcover hzero s l b hl
  intro i j
  rw [hdelta]
  congr 1
  apply hinj i j
  rw [map_sub,hright,hleft,hb,hb,hv]

end Gluing
end
end PaperIIClean.Manuscript.AffineVanishing
#print axioms PaperIIClean.Manuscript.AffineVanishing.glue_corrected_section_lifts
#print axioms PaperIIClean.Manuscript.AffineVanishing.principal_cover_glue_section_lift

/-! Assemble the verified structure-sheaf dimension and the actual
derived comparison. The two affine vanishing facts and the scalar
linearity of the canonical boundary remain exposed obligations. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Abelian
open AlgebraicGeometry Polynomial
noncomputable section
universe uGenus

variable (L : Type uGenus) [Field L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "Jc" => Opens.grothendieckTopology (Xc)
local notation "F" => curveAdditiveStructureSheaf L N g xi hd
local notation "S" => curveMayerVietorisSquare L N g xi hd
local notation "i0" => curveAffineChartInclusion L N g xi hd
local notation "i01" => affineOverlapInclusion L N xi ≫ i0
local notation "U01" => i01 ''ᵁ ⊤
local notation "R01" => Γ(Xc,U01)
local instance genusHasExt : HasExt.{uGenus} (Sheaf Jc AddCommGrpCat.{uGenus}) :=
  hasExt_of_enoughInjectives _
local instance genusSectionAlgebra : Algebra L R01 :=
  transportedSectionAlgebra L (curveOverlapSectionIso L N g xi hd)

/-- Conditional coordinates for the actual derived group, not a
substitute definition of geometric cohomology. -/
def curveDerivedCoordinateAddEquiv
    (h0 : Subsingleton ((F).H' 1 (S).X₂))
    (h1 : Subsingleton ((F).H' 1 (S).X₃)) :
    (F).H' 1 (S).X₄ ≃+ (Fin g →₀ L) :=
  (curveCechDerivedAddEquiv L N g xi hd h0 h1).symm.trans
    (sheafCechCokernelEquiv L N g xi hd).toAddEquiv

set_option backward.isDefEq.respectTransparency false in
/-- Genus assembly for the actual derived group with its scalar
action, once the boundary has been checked to respect that action. -/
theorem curve_derived_finrank_of_affine_vanishing
    [Module L ((F).H' 1 (S).X₄)]
    (h0 : Subsingleton ((F).H' 1 (S).X₂))
    (h1 : Subsingleton ((F).H' 1 (S).X₃))
    (hscalar : ∀ c : L, ∀ x : R01,
      curveSectionBoundary L N g xi hd (c • x) =
        c • curveSectionBoundary L N g xi hd x) :
    Module.finrank L ((F).H' 1 (S).X₄) = g := by
  let b : R01 →ₗ[L] ((F).H' 1 (S).X₄) :=
    { curveSectionBoundary L N g xi hd with map_smul' := hscalar }
  have hs : Function.Surjective b :=
    curve_section_boundary_surjective L N g xi hd h0 h1
  have hk : LinearMap.ker b = sheafCechImage L N g xi hd := by
    ext x
    change x ∈ (curveSectionBoundary L N g xi hd).ker ↔
      x ∈ (sheafCechImage L N g xi hd).toAddSubgroup
    rw [curve_section_boundary_kernel]
  calc
    Module.finrank L ((F).H' 1 (S).X₄) =
      Module.finrank L (R01 ⧸ LinearMap.ker b) :=
        (LinearEquiv.finrank_eq (b.quotKerEquivOfSurjective hs)).symm
    _ = g := by rw [hk]; exact sheaf_cech_cokernel_dimension L N g xi hd

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.curveDerivedCoordinateAddEquiv
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_derived_finrank_of_affine_vanishing

/-! A pointed actual quotient scheme. The rational branch point
(Z,W)=(2,0) gives a base point for a subsequent degree-zero Picard
functor/Jacobian construction; no representability is claimed here. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
noncomputable section
universe uJacPoint
variable (L : Type uJacPoint) [Field L]

def branchBasePointRingMap (N : ℕ) (xi : ℚ) :
    affineCoordinateRing L N xi →+* L :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (RingHom.id L) (2 : L)) 0 (by
    change (X^2 - C (Module42.manuscriptBranch L N xi)).eval₂
      (Polynomial.eval₂RingHom (RingHom.id L) (2 : L)) 0 = 0
    simp [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C, Module42.manuscriptBranch])

theorem branch_base_point_coordinates (N : ℕ) (xi : ℚ) :
    branchBasePointRingMap L N xi (affineBaseCoordinate L N xi) = 2 ∧
    branchBasePointRingMap L N xi (AdjoinRoot.root (branchEquation L N xi)) = 0 := by
  constructor
  · change branchBasePointRingMap L N xi (AdjoinRoot.of (branchEquation L N xi) X) = 2
    rw [branchBasePointRingMap, AdjoinRoot.lift_of]
    simp
  · rw [branchBasePointRingMap,AdjoinRoot.lift_root]

theorem branch_base_point_constants (N : ℕ) (xi : ℚ) :
    (branchBasePointRingMap L N xi).comp
      ((algebraMap (Polynomial L) (affineCoordinateRing L N xi)).comp C) =
        RingHom.id L := by
  apply RingHom.ext
  intro c
  change branchBasePointRingMap L N xi (AdjoinRoot.of (branchEquation L N xi) (C c)) = c
  rw [branchBasePointRingMap, AdjoinRoot.lift_of]
  simp

variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)

def curveBranchBasePoint :
    Spec (CommRingCat.of L) ⟶ gluedQuotientCurve L N g xi hd :=
  Spec.map (CommRingCat.ofHom (branchBasePointRingMap L N xi)) ≫
    curveAffineChartInclusion L N g xi hd

set_option backward.isDefEq.respectTransparency false in
/-- The branch point is a section of the actual structural map,
not merely a pair of field elements satisfying an equation. -/
theorem curve_branch_base_point_section :
    curveBranchBasePoint L N g xi hd ≫ gluedCurveStructure L N g xi hd =
      𝟙 (Spec (CommRingCat.of L)) := by
  unfold curveBranchBasePoint
  rw [Category.assoc]
  change Spec.map (CommRingCat.ofHom (branchBasePointRingMap L N xi)) ≫
    ((quotientCurveGlueData L N g xi hd).ι (ULift.up false) ≫
      gluedCurveStructure L N g xi hd) = _
  rw [glued_curve_structure_left]
  have h := congrArg (fun k : L →+* L => Spec.map (CommRingCat.ofHom k))
    (branch_base_point_constants L N xi)
  simpa [affineCoverMap,baseAffineStructure,CommRingCat.ofHom_comp,Spec.map_comp,
    Category.assoc] using h

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.branch_base_point_coordinates
#print axioms PaperIIClean.Manuscript.ToricGeometry.branch_base_point_constants
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_branch_base_point_section



/-! Actual principal-open localization inside the function field.
The assumptions here are the genuine integral-scheme and affine-open
conditions, not acyclicity. These lemmas supply both denominator
clearing and realization for the previously verified gluing argument. -/
namespace PaperIIClean.Manuscript.AffineVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe uFrac
variable (X : Scheme.{uFrac}) [IsIntegral X]

set_option backward.isDefEq.respectTransparency false in
theorem germ_restriction_function_field {U V : X.Opens}
    [Nonempty U] [Nonempty V] (i : V ⟶ U) (b : Γ(X,U)) :
    X.germToFunctionField V (X.presheaf.map i.op b) =
      X.germToFunctionField U b := by
  have hv : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
      (by simpa using (inferInstance : Nonempty V))
  first
  | exact (X.presheaf.germ_res_apply i (genericPoint X) hv b).symm
  | exact X.presheaf.germ_res_apply i (genericPoint X) hv b

variable {U : X.Opens} [Nonempty U]
variable (hU : IsAffineOpen U) (f : Γ(X,U))
variable [Nonempty (X.basicOpen f)]
local notation "V" => X.basicOpen f
local notation "R" => (X.presheaf.obj (op U))
local notation "A" => (X.presheaf.obj (op V))
local notation "K" => X.functionField

set_option backward.isDefEq.respectTransparency false in
theorem basic_open_germ_algebraMap (b : R) :
    X.germToFunctionField V (algebraMap R A b) =
      X.germToFunctionField U b := by
  change X.germToFunctionField V
    (X.presheaf.map (X.basicOpen_le f).hom.op b) = _
  exact germ_restriction_function_field X (X.basicOpen_le f).hom b

include hU

set_option backward.isDefEq.respectTransparency false in
theorem basic_open_fraction_clear (b : A) :
    ∃ (m : ℕ) (c : R),
      X.germToFunctionField V b * (X.germToFunctionField U f)^m =
        X.germToFunctionField U c := by
  letI : IsLocalization.Away f A := hU.isLocalization_basicOpen f
  obtain ⟨m,c,hc⟩ := IsLocalization.Away.surj f b
  refine ⟨m,c,?_⟩
  have h := congrArg (X.germToFunctionField V).hom hc
  change (X.germToFunctionField V).hom (b * (algebraMap R A f)^m) =
    (X.germToFunctionField V).hom (algebraMap R A c) at h
  rw [map_mul,map_pow,basic_open_germ_algebraMap X f,
    basic_open_germ_algebraMap X f] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem basic_open_fraction_realize (hf : X.germToFunctionField U f ≠ 0)
    (m : ℕ) (v : K) (c : R)
    (hc : v * (X.germToFunctionField U f)^m =
      X.germToFunctionField U c) :
    ∃ b : A, X.germToFunctionField V b = v := by
  letI : IsLocalization.Away f A := hU.isLocalization_basicOpen f
  let b : A := algebraMap R A c * (IsLocalization.Away.invSelf f)^m
  have hb : b * (algebraMap R A f)^m = algebraMap R A c := by
    dsimp [b]
    rw [mul_assoc,← mul_pow,
      mul_comm (IsLocalization.Away.invSelf f) (algebraMap R A f),
      IsLocalization.Away.mul_invSelf,one_pow,mul_one]
  refine ⟨b,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero m hf)
  have h := congrArg (X.germToFunctionField V).hom hb
  change (X.germToFunctionField V).hom (b * (algebraMap R A f)^m) =
    (X.germToFunctionField V).hom (algebraMap R A c) at h
  rw [map_mul,map_pow,basic_open_germ_algebraMap X f,
    basic_open_germ_algebraMap X f] at h
  exact h.trans hc.symm

/-- The image of sections on a principal open in the actual function
field is precisely the set of fractions with powers of f as denominator. -/
theorem basic_open_fraction_iff (hf : X.germToFunctionField U f ≠ 0)
    (v : K) :
    (∃ b : A, X.germToFunctionField V b = v) ↔
      ∃ (m : ℕ) (c : R), v * (X.germToFunctionField U f)^m =
        X.germToFunctionField U c := by
  constructor
  · rintro ⟨b,rfl⟩
    exact basic_open_fraction_clear X hU f b
  · rintro ⟨m,c,hc⟩
    exact basic_open_fraction_realize X hU f hf m v c hc

end
end PaperIIClean.Manuscript.AffineVanishing
#print axioms PaperIIClean.Manuscript.AffineVanishing.germ_restriction_function_field
#print axioms PaperIIClean.Manuscript.AffineVanishing.basic_open_fraction_iff

/-! Scalar functoriality on genuine Ext groups. The family of
endomorphisms is a scalar representation on the coefficient object;
postcomposition defines the action, rather than transporting an
arbitrary vector-space structure from the Cech quotient. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
noncomputable section
universe uScalar uScalarObj uScalarHom uScalarExt

section ExtScalar
variable {L : Type uScalar} [Field L]
variable {A : Type uScalarObj} [Category.{uScalarHom} A] [Abelian A]
variable [HasExt.{uScalarExt} A] {F : A}
variable (e : L → (F ⟶ F))

def extScalarActionModule (P : A) (n : ℕ)
    (h0 : e 0 = 0) (h1 : e 1 = 𝟙 F)
    (ha : ∀ c d, e (c+d) = e c + e d)
    (hm : ∀ c d, e (c*d) = e d ≫ e c) :
    Module L (Ext.{uScalarExt} P F n) where
  smul c x := x.comp (Ext.mk₀ (e c)) (add_zero n)
  one_smul x := by
    change x.comp (Ext.mk₀ (e 1)) (add_zero n) = x
    rw [h1,Ext.comp_mk₀_id]
  mul_smul c d x := by
    change x.comp (Ext.mk₀ (e (c*d))) (add_zero n) =
      (x.comp (Ext.mk₀ (e d)) (add_zero n)).comp (Ext.mk₀ (e c)) (add_zero n)
    rw [hm,← Ext.mk₀_comp_mk₀,Ext.comp_assoc_of_second_deg_zero]
  smul_zero c := by
    change (0 : Ext P F n).comp (Ext.mk₀ (e c)) (add_zero n) = 0
    simp
  smul_add c x y := by
    change (x+y).comp (Ext.mk₀ (e c)) (add_zero n) = _
    exact Ext.add_comp _ _ _ _
  add_smul c d x := by
    change x.comp (Ext.mk₀ (e (c+d))) (add_zero n) =
      x.comp (Ext.mk₀ (e c)) (add_zero n) + x.comp (Ext.mk₀ (e d)) (add_zero n)
    rw [ha,Ext.mk₀_add,Ext.comp_add]
  zero_smul x := by
    change x.comp (Ext.mk₀ (e 0)) (add_zero n) = 0
    rw [h0,Ext.mk₀_zero,Ext.comp_zero]

/-- The contravariant connecting operation commutes with the genuine
action on the coefficient object, by associativity of Yoneda products. -/
theorem ext_boundary_scalar_natural {P Q : A} (k n m : ℕ) (h : k+n=m)
    (d : Ext.{uScalarExt} P Q k) (x : Ext.{uScalarExt} Q F n) (c : L) :
    d.comp (x.comp (Ext.mk₀ (e c)) (add_zero n)) h =
      (d.comp x h).comp (Ext.mk₀ (e c)) (add_zero m) :=
  (Ext.comp_assoc_of_third_deg_zero d x (Ext.mk₀ (e c)) h).symm

end ExtScalar

section SchemeScalar
open AlgebraicGeometry
variable (X : Scheme.{uScalar})

def schemeAdditiveStructureSheaf :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{uScalar} :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ RingCat.{uScalar} AddCommGrpCat.{uScalar})).obj
    ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{uScalar} RingCat.{uScalar})).obj X.sheaf)

def scalarSectionAt (c : Γ(X,⊤)) (U : X.Opens) : Γ(X,U) :=
  X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op c

set_option backward.isDefEq.respectTransparency false in
theorem scalar_section_restriction (c : Γ(X,⊤))
    {U V : X.Opens} (i : V ⟶ U) :
    X.presheaf.map i.op (scalarSectionAt X c U) =
      scalarSectionAt X c V := by
  unfold scalarSectionAt
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- Actual multiplication by a global section on the additive
structure sheaf, with naturality under restriction. -/
def structureSheafScalarEnd (c : Γ(X,⊤)) :
    schemeAdditiveStructureSheaf X ⟶ schemeAdditiveStructureSheaf X :=
  InducedCategory.homMk
    { app := fun U => by
        change AddCommGrpCat.of (X.presheaf.obj U) ⟶ AddCommGrpCat.of (X.presheaf.obj U)
        exact AddCommGrpCat.ofHom
          { toFun := fun (x : X.presheaf.obj U) => scalarSectionAt X c U.unop * x
            map_zero' := mul_zero _
            map_add' := fun x y => mul_add _ x y }
      naturality := by
        intro U V i
        ext x
        change ↥(X.presheaf.obj U) at x
        symm
        change X.presheaf.map i (scalarSectionAt X c U.unop * x) =
          scalarSectionAt X c V.unop * X.presheaf.map i x
        rw [map_mul]
        congr 1
        exact scalar_section_restriction X c i.unop }

/-- Evaluate the actual sheaf endomorphism on a section. -/
set_option backward.isDefEq.respectTransparency false in
theorem structure_sheaf_scalar_end_app (c : Γ(X,⊤)) (U : X.Opens)
    (x : Γ(X,U)) :
    (show Γ(X,U) from (structureSheafScalarEnd X c).hom.app (op U) x) =
      scalarSectionAt X c U * x := by
  rfl

end SchemeScalar
end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.extScalarActionModule
#print axioms PaperIIClean.Manuscript.ToricGeometry.ext_boundary_scalar_natural
#print axioms PaperIIClean.Manuscript.ToricGeometry.structureSheafScalarEnd
#print axioms PaperIIClean.Manuscript.ToricGeometry.structure_sheaf_scalar_end_app

/-! Actual stalk localization and the valuation criterion.
Dedekindness of the affine coordinate rings is not assumed silently;
this theorem identifies the exact remaining commutative-algebra
obligation for the geometric extension. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe uStalk
variable (X : Scheme.{uStalk}) [IsIntegral X]

set_option backward.isDefEq.respectTransparency false in
theorem valuation_stalk_of_dedekind_affine {U : X.Opens}
    (hU : IsAffineOpen U) [IsDedekindDomain Γ(X,U)] (x : U) :
    ValuationRing (X.presheaf.stalk x) := by
  letI : Algebra Γ(X,U) (X.presheaf.stalk x) :=
    X.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf x).asIdeal := hU.isLocalization_stalk x
  letI : IsDedekindDomain (X.presheaf.stalk x) :=
    IsLocalization.AtPrime.isDedekindDomain Γ(X,U)
      (hU.primeIdealOf x).asIdeal (X.presheaf.stalk x)
  letI : IsPrincipalIdealRing (X.presheaf.stalk x) := inferInstance
  infer_instance

theorem valuation_stalks_of_dedekind_two_cover
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    [IsDedekindDomain Γ(X,U)] [IsDedekindDomain Γ(X,V)]
    (hc : U ⊔ V = ⊤) (x : X) :
    ValuationRing (X.presheaf.stalk x) := by
  have hx : x ∈ U ⊔ V := by rw [hc]; trivial
  rcases hx with hx | hx
  · exact valuation_stalk_of_dedekind_affine X hU ⟨x,hx⟩
  · exact valuation_stalk_of_dedekind_affine X hV ⟨x,hx⟩

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.valuation_stalk_of_dedekind_affine
#print axioms PaperIIClean.Manuscript.ToricGeometry.valuation_stalks_of_dedekind_two_cover

/-! Pointed compatibility of the old-denominator map on the
actual affine coordinate rings. This is the base-point prerequisite
for pullback/norm on a pointed Picard/Jacobian functor. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
noncomputable section
variable (L : Type*) [Field L] [CharZero L]

theorem dickson_at_two_for_old_map (j : ℕ) :
    (Module26.D L j).eval 2 = 2 := by
  have h := Module26.D_eval (1 : L) (by simp : (1 : L) ≠ 0) j
  simpa [one_add_one_eq_two] using h

set_option backward.isDefEq.respectTransparency false in
theorem old_affine_point_ring_compatibility (n k : ℕ) (xi : ℚ) :
    (branchBasePointRingMap L (n*(2*k+1)) xi).comp
      (oldAffineRingMap L n k xi) = branchBasePointRingMap L n xi := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change branchBasePointRingMap L (n*(2*k+1)) xi
      (oldAffineRingMap L n k xi (AdjoinRoot.of (branchEquation L n xi) a)) = _
    rw [oldAffineRingMap,AdjoinRoot.lift_of]
    change branchBasePointRingMap L (n*(2*k+1)) xi
      (AdjoinRoot.of (branchEquation L (n*(2*k+1)) xi)
        (a.comp (Module26.D L (2*k+1)))) =
        branchBasePointRingMap L n xi (AdjoinRoot.of (branchEquation L n xi) a)
    rw [branchBasePointRingMap,AdjoinRoot.lift_of,branchBasePointRingMap,AdjoinRoot.lift_of]
    simp [Polynomial.eval₂_eq_eval_map,Polynomial.eval_comp,dickson_at_two_for_old_map]
  · change branchBasePointRingMap L (n*(2*k+1)) xi
      (oldAffineRingMap L n k xi (AdjoinRoot.root (branchEquation L n xi))) = _
    rw [(old_affine_ring_map_coordinates L n k xi).2,oldAffineRoot,map_mul,
      (branch_base_point_coordinates L (n*(2*k+1)) xi).2,
      (branch_base_point_coordinates L n xi).2,mul_zero]

theorem old_affine_point_scheme_compatibility (n k : ℕ) (xi : ℚ) :
    Spec.map (CommRingCat.ofHom (branchBasePointRingMap L (n*(2*k+1)) xi)) ≫
      oldAffineCurveMap L n k xi =
    Spec.map (CommRingCat.ofHom (branchBasePointRingMap L n xi)) := by
  unfold oldAffineCurveMap
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,old_affine_point_ring_compatibility]

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.old_affine_point_ring_compatibility
#print axioms PaperIIClean.Manuscript.ToricGeometry.old_affine_point_scheme_compatibility

/-! DDMM: transfer the exact branch degree and separability from
the prescribed algebraic closure to the actual p-adic base field,
then assemble the smooth proper pointed curve. The conclusion
does not yet assert reduction of a Jacobian. -/
namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (z : K) (xi : ℚ)
local notation "T" => AlgebraicClosure ℚ_[p]
local notation "P" => manuscriptBranch T (p^a) xi
local notation "P₀" => manuscriptBranch ℚ_[p] (p^a) xi

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ddmm_actual_padic_curve_prerequisites
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap ℚ_[p] T)))
    (hn : -WithZero.log (u (p : T)) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    (hxi : xi ≠ 0) (hxi1 : xi ≠ 1) (hN : 5 ≤ p^a)
    (hcase : (5 ≤ p ∧
      (2*(a : ℚ)+1 ≤ (padicValRat p xi : ℚ) ∨
       2*(a : ℚ)+1 ≤ (padicValRat p (1-xi) : ℚ))) ∨
      (p = 3 ∧ 2 ≤ a ∧
      (2*(a : ℚ)+2 ≤ (padicValRat p xi : ℚ) ∨
       2*(a : ℚ)+2 ≤ (padicValRat p (1-xi) : ℚ)))) :
    (P₀).Separable ∧ ∃ (g : ℕ) (hd : (P₀).natDegree = 2*g+2),
      2 ≤ g ∧ g = (p^a-1)/2 ∧
      Smooth (gluedCurveStructure ℚ_[p] (p^a) g xi hd) ∧
      IsProper (gluedCurveStructure ℚ_[p] (p^a) g xi hd) ∧
      (curveBranchBasePoint ℚ_[p] (p^a) g xi hd ≫
        gluedCurveStructure ℚ_[p] (p^a) g xi hd =
          𝟙 (Spec (CommRingCat.of ℚ_[p]))) ∧
      ∃ R : Finset T,
        (∀ y : T, (P).eval y = 0 ↔ y ∈ R) ∧ R.card = p^a+1 ∧
        (∀ C : Finset T, Module34.IsCluster u R C →
          ((Module41.allChildren u R C).filter (fun S => S.card % 2 = 1)).card ≤ 2) := by
  obtain ⟨_,hs,hd,R,hr,hc,hpar,g,hg,hdeg⟩ :=
    ddmm_two_cusp_prescribed_arithmetic p a z xi u hbase hn hz ho hxi hxi1 hN hcase
  have hm : (P₀).map (algebraMap ℚ_[p] T) = P :=
    manuscriptBranch_map (algebraMap ℚ_[p] T) (p^a) xi
  have hsmap : ((P₀).map (algebraMap ℚ_[p] T)).Separable := by
    rw [hm]
    exact hs
  have hs₀ : (P₀).Separable :=
    (Polynomial.separable_map (algebraMap ℚ_[p] T)).mp hsmap
  have hd₀ : (P₀).natDegree = 2*g+2 := by
    calc
      (P₀).natDegree = ((P₀).map (algebraMap ℚ_[p] T)).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[p] T).injective (P₀)).symm
      _ = 2*g+2 := by rw [hm,hdeg]
  refine ⟨hs₀,g,hd₀,hg,?_,glued_curve_smooth ℚ_[p] (p^a) g xi hd₀ hs₀,
    glued_curve_absolute_proper ℚ_[p] (p^a) g xi hd₀,
    curve_branch_base_point_section ℚ_[p] (p^a) g xi hd₀,R,hr,hc,hpar⟩
  omega

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.ddmm_actual_padic_curve_prerequisites



/-! An actual finite principal-open lifting cover for an epimorphism
of abelian sheaves. Exactness on sections at the middle term is
left exactness, not a claim that the section functor preserves epis. -/
namespace PaperIIClean.Manuscript.AffineVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace TopologicalSpace.Opens CategoryTheory.Abelian
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
universe uActual

section ExactSections
variable {X : TopCat.{uActual}}
local notation "J" => Opens.grothendieckTopology X

def openSectionFunctor (U : Opens X) : Sheaf J AddCommGrpCat.{uActual} ⥤ AddCommGrpCat.{uActual} :=
  sheafToPresheaf J AddCommGrpCat.{uActual} ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{uActual}).obj (op U)

set_option backward.isDefEq.respectTransparency false in
theorem section_exact_middle (S : ShortComplex (Sheaf J AddCommGrpCat.{uActual}))
    (hS : S.ShortExact) (U : Opens X)
    (x : S.X₂.obj.obj (op U)) (hx : S.g.hom.app (op U) x = 0) :
    ∃ y : S.X₁.obj.obj (op U), S.f.hom.app (op U) y = x := by
  let E := openSectionFunctor U
  letI : E.PreservesZeroMorphisms :=
    { map_zero := fun A B => by rfl }
  letI : PreservesLimit (parallelPair S.g 0) E := by
    dsimp [E,openSectionFunctor]
    infer_instance
  have hE : (S.map E).Exact :=
    hS.exact.map_of_mono_of_preservesKernel E hS.mono_f (by infer_instance)
  exact ((S.map E).ab_exact_iff.mp hE) x hx

set_option backward.isDefEq.respectTransparency false in
theorem section_mono_injective {F G : Sheaf J AddCommGrpCat.{uActual}} (a : F ⟶ G)
    [Mono a] (U : Opens X) : Function.Injective (a.hom.app (op U)) := by
  let E := openSectionFunctor U
  letI : E.PreservesMonomorphisms := by
    dsimp [E,openSectionFunctor]
    infer_instance
  have h : Mono (E.map a) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective (E.map a)).mp h

def sectionRes (F : Sheaf J AddCommGrpCat.{uActual}) {U V : Opens X} (h : U ≤ V)
    (s : F.obj.obj (op V)) : F.obj.obj (op U) :=
  F.obj.map (homOfLE h).op s

theorem section_res_trans (F : Sheaf J AddCommGrpCat.{uActual}) {U V W : Opens X}
    (h : U ≤ V) (k : V ≤ W) (s : F.obj.obj (op W)) :
    sectionRes F h (sectionRes F k s) = sectionRes F (h.trans k) s := by
  unfold sectionRes
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  congr 1

theorem section_res_add (F : Sheaf J AddCommGrpCat.{uActual}) {U V : Opens X} (h : U ≤ V)
    (s t : F.obj.obj (op V)) :
    sectionRes F h (s+t) = sectionRes F h s + sectionRes F h t :=
  map_add _ _ _

theorem section_res_sub (F : Sheaf J AddCommGrpCat.{uActual}) {U V : Opens X} (h : U ≤ V)
    (s t : F.obj.obj (op V)) :
    sectionRes F h (s-t) = sectionRes F h s - sectionRes F h t :=
  map_sub _ _ _

theorem section_res_natural {F G : Sheaf J AddCommGrpCat.{uActual}} (a : F ⟶ G)
    {U V : Opens X} (h : U ≤ V) (s : F.obj.obj (op V)) :
    sectionRes G h (a.hom.app (op V) s) =
      a.hom.app (op U) (sectionRes F h s) := by
  unfold sectionRes
  rw [← NatTrans.naturality_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Differences of genuine local lifts lie in the actual image of
the coefficient sheaf, by exactness at the middle term. -/
theorem local_lift_difference {S : ShortComplex (Sheaf J AddCommGrpCat.{uActual})}
    (hS : S.ShortExact) {V : Opens X} {ι : Type uActual}
    (U : ι → Opens X) (inc : ∀ i, U i ≤ V)
    (s : S.X₃.obj.obj (op V)) (l : ∀ i, S.X₂.obj.obj (op (U i)))
    (hl : ∀ i, S.g.hom.app (op (U i)) (l i) = sectionRes S.X₃ (inc i) s)
    (i j : ι) :
    ∃ c : S.X₁.obj.obj (op (U i ⊓ U j)),
      S.f.hom.app (op (U i ⊓ U j)) c =
        sectionRes S.X₂ inf_le_right (l j) -
          sectionRes S.X₂ inf_le_left (l i) := by
  apply section_exact_middle S hS
  rw [map_sub,← section_res_natural,← section_res_natural,hl j,hl i,
    section_res_trans,section_res_trans,sub_self]

set_option backward.isDefEq.respectTransparency false in
theorem local_lift_cocycle_on_triple {S : ShortComplex (Sheaf J AddCommGrpCat.{uActual})}
    (hS : S.ShortExact) {ι : Type uActual} (U : ι → Opens X)
    (l : ∀ i, S.X₂.obj.obj (op (U i)))
    (c : ∀ i j, S.X₁.obj.obj (op (U i ⊓ U j)))
    (hc : ∀ i j, S.f.hom.app (op (U i ⊓ U j)) (c i j) =
      sectionRes S.X₂ inf_le_right (l j) -
        sectionRes S.X₂ inf_le_left (l i))
    (i j k : ι) (W : Opens X)
    (hij : W ≤ U i ⊓ U j) (hjk : W ≤ U j ⊓ U k)
    (hik : W ≤ U i ⊓ U k) :
    sectionRes S.X₁ hij (c i j) + sectionRes S.X₁ hjk (c j k) =
      sectionRes S.X₁ hik (c i k) := by
  letI : Mono S.f := hS.mono_f
  apply section_mono_injective S.f W
  rw [map_add,← section_res_natural,← section_res_natural,← section_res_natural,
    hc i j,hc j k,hc i k]
  simp only [section_res_sub,section_res_trans]
  abel

end ExactSections

section PrincipalLifts
variable (X : Scheme.{uActual})
variable {I Q : TopCat.Sheaf AddCommGrpCat.{uActual} X}
variable (q : I ⟶ Q) [Epi q]
variable {V : X.Opens} (hV : IsAffineOpen V)
local notation "R" => (X.presheaf.obj (op V))
include q hV

set_option backward.isDefEq.respectTransparency false in
/-- A finite principal cover with actual local section lifts, obtained
from the epi property, the basis of an affine open, and the unit ideal. -/
theorem finite_principal_lifting_cover (s : Q.obj.obj (op V)) :
    ∃ t : Finset R, Ideal.span (↑t : Set R) = ⊤ ∧
      ∀ f ∈ t, Nonempty (X.basicOpen f) ∧
        ∃ l : I.obj.obj (op (X.basicOpen f)),
          q.hom.app (op (X.basicOpen f)) l =
            sectionRes Q (X.basicOpen_le f) s := by
  classical
  let B : Set R := {f | Nonempty (X.basicOpen f) ∧
    ∃ l : I.obj.obj (op (X.basicOpen f)),
      q.hom.app (op (X.basicOpen f)) l =
        sectionRes Q (X.basicOpen_le f) s}
  have hloc := (TopCat.Presheaf.isLocallySurjective_iff q.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi q).mpr inferInstance)
  have hB : Ideal.span B = ⊤ := by
    apply (hV.self_le_iSup_basicOpen_iff (s := B)).mp
    intro x hx
    obtain ⟨W,hWV,⟨l,hl⟩,hxW⟩ := hloc V s x hx
    obtain ⟨f,hfW,hxf⟩ := hV.exists_basicOpen_le ⟨x,hxW⟩ hx
    have hfB : f ∈ B := by
      refine ⟨⟨⟨x,hxf⟩⟩,sectionRes I hfW l,?_⟩
      rw [← section_res_natural]
      change sectionRes Q hfW (q.hom.app (op W) l) = _
      change q.hom.app (op W) l = sectionRes Q hWV s at hl
      rw [hl,section_res_trans]
    exact Opens.mem_iSup.mpr ⟨⟨f,hfB⟩,hxf⟩
  obtain ⟨t,ht,hspan⟩ := (Ideal.span_eq_top_iff_finite B).mp hB
  exact ⟨t,hspan,fun f hf => ht hf⟩

end PrincipalLifts

section IntegralAffine
variable (X : Scheme.{uActual}) [IsIntegral X]
variable {V : X.Opens} [Nonempty V] (hV : IsAffineOpen V)
local notation "R" => (X.presheaf.obj (op V))
local notation "K" => X.functionField
local notation "F" => schemeAdditiveStructureSheaf X

theorem nonempty_basic_open_germ_ne_zero (f : R) [Nonempty (X.basicOpen f)] :
    X.germToFunctionField V f ≠ 0 := by
  intro h
  have hf : f = 0 := (X.germToFunctionField_injective V) (by simpa using h)
  have he : X.basicOpen f = ⊥ := basicOpen_eq_bot_iff f |>.mpr hf
  have hh := (inferInstance : Nonempty (X.basicOpen f))
  rw [he] at hh
  simpa using hh

theorem basic_open_generic_mem (f : R) [Nonempty (X.basicOpen f)] :
    genericPoint X ∈ X.basicOpen f :=
  ((genericPoint_spec X).mem_open_set_iff (X.basicOpen f).isOpen).mpr
    (by simpa using (inferInstance : Nonempty (X.basicOpen f)))

include hV in
set_option backward.isDefEq.respectTransparency false in
theorem basic_open_overlap_fraction_clear (f g : R)
    (W : X.Opens) [Nonempty W] (hW : W = X.basicOpen f ⊓ X.basicOpen g)
    (b : Γ(X,W)) :
    ∃ (m : ℕ) (c : R),
      X.germToFunctionField W b *
        (X.germToFunctionField V (f*g))^m = X.germToFunctionField V c := by
  have he : W = X.basicOpen (f*g) := by
    rw [hW,Scheme.basicOpen_mul]
  letI : Nonempty (X.basicOpen (f*g)) := he ▸ (inferInstance : Nonempty W)
  let i : X.basicOpen (f*g) ⟶ W := homOfLE he.ge
  obtain ⟨m,c,hc⟩ := basic_open_fraction_clear X hV (f*g) (X.presheaf.map i.op b)
  rw [germ_restriction_function_field X i b] at hc
  exact ⟨m,c,hc⟩

set_option backward.isDefEq.respectTransparency false in
theorem germ_section_res {U W : X.Opens} [Nonempty U] [Nonempty W]
    (h : U ≤ W) (b : (F).obj.obj (op W)) :
    X.germToFunctionField U (sectionRes F h b) = X.germToFunctionField W b :=
  germ_restriction_function_field X (homOfLE h) b

include hV in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Candidate full degree-zero lifting theorem on an integral affine
open. No section-surjectivity, cocycle splitting, or cohomology
vanishing is assumed. The finite cover comes from actual sheaf epis. -/
theorem integral_affine_injective_presentation_lifts
    (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{uActual} X))
    (hF : S.X₁ = F) (hS : S.ShortExact) :
    Function.Surjective (S.g.hom.app (op V)) := by
  classical
  rcases S with @⟨F',I,Q,a,q,hz⟩
  change F' = F at hF
  subst F'
  let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{uActual} X) := ShortComplex.mk a q hz
  change S.ShortExact at hS
  change Function.Surjective (S.g.hom.app (op V))
  letI : Epi S.g := hS.epi_g
  intro s
  obtain ⟨t,ht,hloc⟩ := finite_principal_lifting_cover X S.g hV s
  let f : t → R := fun i => i.1
  let U : t → X.Opens := fun i => X.basicOpen (f i)
  have hf : Ideal.span (Set.range f) = ⊤ := by
    convert ht using 1
    ext x
    simp [f]
  have hcover : V ≤ iSup U := by
    have h := (hV.self_le_iSup_basicOpen_iff (s := (↑t : Set R))).mpr ht
    exact h
  have inc : ∀ i, U i ≤ V := fun i => X.basicOpen_le (f i)
  haveI hnon (i : t) : Nonempty (U i) := (hloc i.1 i.2).1
  have hη (i : t) : genericPoint X ∈ U i :=
    basic_open_generic_mem X (f i)
  let W₂ (i j : t) : X.Opens := U i ⊓ U j
  haveI hnonij (i j : t) : Nonempty (W₂ i j) :=
    ⟨⟨genericPoint X,hη i,hη j⟩⟩
  have hl (i : t) : ∃ l : S.X₂.obj.obj (op (U i)),
      S.g.hom.app (op (U i)) l = sectionRes S.X₃ (inc i) s :=
    (hloc i.1 i.2).2
  choose l hl using hl
  have hc (i j : t) : ∃ c : S.X₁.obj.obj (op (U i ⊓ U j)),
      S.f.hom.app (op (U i ⊓ U j)) c =
        sectionRes S.X₂ inf_le_right (l j) -
          sectionRes S.X₂ inf_le_left (l i) :=
    local_lift_difference hS U inc s l hl i j
  choose c hc using hc
  -- Identify the coefficient object, retaining the actual section maps.
  let e (i : t) : S.X₁.obj.obj (op (U i)) →+ K :=
    (X.germToFunctionField (U i)).hom.toAddMonoidHom
  let eij (i j : t) : S.X₁.obj.obj (op (U i ⊓ U j)) →+ K :=
    (X.germToFunctionField (W₂ i j)).hom.toAddMonoidHom
  have hinj (i j : t) : Function.Injective (eij i j) := by
    dsimp [eij]
    exact X.germToFunctionField_injective (W₂ i j)
  have hleft (i j : t) (b : S.X₁.obj.obj (op (U i))) :
      eij i j (sectionRes S.X₁ inf_le_left b) = e i b := by
    dsimp [eij,e]
    exact germ_section_res X inf_le_left b
  have hright (i j : t) (b : S.X₁.obj.obj (op (U j))) :
      eij i j (sectionRes S.X₁ inf_le_right b) = e j b := by
    dsimp [eij,e]
    exact germ_section_res X inf_le_right b
  have hlocal (i : t) (m : ℕ) (v : K) (w : R)
      (hv : v * algebraMap R K (f i)^m = algebraMap R K w) :
      ∃ b : S.X₁.obj.obj (op (U i)), e i b = v := by
    dsimp [e]
    exact basic_open_fraction_realize X hV (f i)
      (nonempty_basic_open_germ_ne_zero X (f i)) m v w hv
  have htriple (i j k : t) :
      eij i j (c i j) + eij j k (c j k) = eij i k (c i k) := by
    let W := U i ⊓ U j ⊓ U k
    have hij : W ≤ U i ⊓ U j := inf_le_left
    have hjk : W ≤ U j ⊓ U k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have hik : W ≤ U i ⊓ U k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    haveI : Nonempty W := ⟨⟨genericPoint X,⟨hη i,hη j⟩,hη k⟩⟩
    have h := local_lift_cocycle_on_triple hS U l c hc i j k W hij hjk hik
    dsimp [eij]
    have h' := congrArg (X.germToFunctionField W).hom h
    change X.germToFunctionField W
      (sectionRes F hij (c i j) + sectionRes F hjk (c j k)) =
      X.germToFunctionField W (sectionRes F hik (c i k)) at h'
    rw [map_add,germ_section_res,germ_section_res,germ_section_res] at h'
    exact h'
  have hdenom (i j : t) : ∃ (m : ℕ) (w : R),
      eij i j (c i j) * algebraMap R K (f i*f j)^m = algebraMap R K w := by
    dsimp [eij]
    exact basic_open_overlap_fraction_clear X hV (f i) (f j) (W₂ i j) rfl (c i j)
  apply principal_cover_glue_section_lift S.f S.g U V
    (fun i => homOfLE (inc i)) hcover f hf e eij hinj hleft hright
    hlocal S.zero s l hl c htriple hdenom
  intro i j
  exact (hc i j).symm

end IntegralAffine
end
end PaperIIClean.Manuscript.AffineVanishing
#print axioms PaperIIClean.Manuscript.AffineVanishing.section_exact_middle
#print axioms PaperIIClean.Manuscript.AffineVanishing.finite_principal_lifting_cover
#print axioms PaperIIClean.Manuscript.AffineVanishing.local_lift_cocycle_on_triple
#print axioms PaperIIClean.Manuscript.AffineVanishing.integral_affine_injective_presentation_lifts

/-! Canonical coefficient scalar laws on the actual additive sheaf.
The section algebra comes from a given ring map into the actual global
sections, so no transported arbitrary vector space is involved. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
noncomputable section
universe uCanon
variable (X : Scheme.{uCanon})

set_option backward.isDefEq.respectTransparency false in
theorem scalar_end_zero :
    structureSheafScalarEnd X (0 : Γ(X,⊤)) = 0 := by
  apply Sheaf.hom_ext
  ext U x
  first
  | change ↥(X.presheaf.obj U) at x
    change (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op (0 : Γ(X,⊤))) * x = 0
    rw [map_zero,zero_mul]
  | simp [structure_sheaf_scalar_end_app, scalarSectionAt, structureSheafScalarEnd, schemeAdditiveStructureSheaf, AddCommGrpCat.hom_add_apply, AddCommGrpCat.comp_apply, add_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem scalar_end_one :
    structureSheafScalarEnd X (1 : Γ(X,⊤)) = 𝟙 (schemeAdditiveStructureSheaf X) := by
  apply Sheaf.hom_ext
  ext U x
  first
  | change ↥(X.presheaf.obj U) at x
    change (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op (1 : Γ(X,⊤))) * x = x
    rw [map_one,one_mul]
  | simp [structure_sheaf_scalar_end_app, scalarSectionAt, structureSheafScalarEnd, schemeAdditiveStructureSheaf, AddCommGrpCat.hom_add_apply, AddCommGrpCat.comp_apply, add_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem scalar_end_add (c d : Γ(X,⊤)) :
    structureSheafScalarEnd X (c+d) =
      structureSheafScalarEnd X c + structureSheafScalarEnd X d := by
  apply Sheaf.hom_ext
  ext U x
  first
  | change ↥(X.presheaf.obj U) at x
    change (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op (c+d)) * x =
      (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op c) * x +
      (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op d) * x
    rw [map_add,add_mul]
  | simp [structure_sheaf_scalar_end_app, scalarSectionAt, structureSheafScalarEnd, schemeAdditiveStructureSheaf, AddCommGrpCat.hom_add_apply, AddCommGrpCat.comp_apply, add_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem scalar_end_mul (c d : Γ(X,⊤)) :
    structureSheafScalarEnd X (c*d) =
      structureSheafScalarEnd X d ≫ structureSheafScalarEnd X c := by
  apply Sheaf.hom_ext
  ext U x
  first
  | change ↥(X.presheaf.obj U) at x
    change (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op (c*d)) * x =
      (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op c) *
        ((X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op d) * x)
    rw [map_mul,mul_assoc]
  | simp [structure_sheaf_scalar_end_app, scalarSectionAt, structureSheafScalarEnd, schemeAdditiveStructureSheaf, AddCommGrpCat.hom_add_apply, AddCommGrpCat.comp_apply, add_mul, mul_assoc]

variable {L : Type uCanon} [Field L]
variable (k : L →+* Γ(X,⊤))
local instance canonicalHasExt :
    HasExt.{uCanon} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{uCanon}) :=
  hasExt_of_enoughInjectives _

/-- The genuine coefficient action on derived sheaf cohomology.
For a curve over L, k is the structural pullback on global sections. -/
def actualCohomologyModule (U : X.Opens) (n : ℕ) :
    Module L ((schemeAdditiveStructureSheaf X).H' n U) :=
  extScalarActionModule (fun c => structureSheafScalarEnd X (k c))
    (freeYonedaSheaf (Opens.grothendieckTopology X) U) n
    (by rw [map_zero,scalar_end_zero])
    (by rw [map_one,scalar_end_one])
    (by intro c d; rw [map_add,scalar_end_add])
    (by intro c d; rw [map_mul,scalar_end_mul])

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.scalar_end_zero
#print axioms PaperIIClean.Manuscript.ToricGeometry.scalar_end_one
#print axioms PaperIIClean.Manuscript.ToricGeometry.scalar_end_add
#print axioms PaperIIClean.Manuscript.ToricGeometry.scalar_end_mul
#print axioms PaperIIClean.Manuscript.ToricGeometry.actualCohomologyModule

/-! Finite integral coordinate algebras over the polynomial PID.
This closes the dimension and Noetherian parts of Dedekindness.
Normality and integrality of the actual curve rings remain explicit. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable (L : Type*) [Field L]
variable (A : Type*) [CommRing A] [IsDomain A] [Algebra (Polynomial L) A]
variable [Module.Finite (Polynomial L) A]
include L in
theorem finite_polynomial_algebra_dimension_le_one :
    Ring.DimensionLEOne A := by
  letI : Algebra.IsIntegral (Polynomial L) A := Algebra.IsIntegral.of_finite (Polynomial L) A
  exact Ring.DimensionLEOne.of_isIntegral (Polynomial L) A

include L in
theorem finite_polynomial_algebra_dedekind [IsIntegrallyClosed A] :
    IsDedekindDomain A := by
  letI : Ring.DimensionLEOne A := finite_polynomial_algebra_dimension_le_one L A
  letI : IsNoetherianRing A := IsNoetherianRing.of_finite (Polynomial L) A
  exact { }

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.finite_polynomial_algebra_dimension_le_one
#print axioms PaperIIClean.Manuscript.ToricGeometry.finite_polynomial_algebra_dedekind



/-! Degree-one cohomology of the actual additive structure sheaf
on a nonempty affine open of an integral scheme. We now take the
injective object and its cokernel from the abelian category itself.
This theorem has no assumed cohomological vanishing or local lifts. -/
namespace PaperIIClean.Manuscript.AffineVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TopologicalSpace PaperIIClean.Manuscript.ToricGeometry
noncomputable section
universe uAffineH
variable (X : Scheme.{uAffineH}) [IsIntegral X]
local notation "F" => schemeAdditiveStructureSheaf X
local notation "J" => Opens.grothendieckTopology X
local instance affineVanishingHasExt :
    HasExt.{uAffineH} (Sheaf J AddCommGrpCat.{uAffineH}) :=
  hasExt_of_enoughInjectives _

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem integral_affine_H_one_vanishes (V : X.Opens) [Nonempty V]
    (hV : IsAffineOpen V) :
    Subsingleton ((F).H' 1 V) := by
  let S := ShortComplex.cokernelSequence (Injective.ι F)
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) ?_ ?_
    · change Mono (Injective.ι F)
      infer_instance
    · change Epi (cokernel.π (Injective.ι F))
      infer_instance
  letI : Injective S.X₂ := by
    change Injective (Injective.under F)
    infer_instance
  have hl : Function.Surjective (S.g.hom.app (op V)) :=
    integral_affine_injective_presentation_lifts X hV S rfl hS
  exact sheaf_H_one_subsingleton_of_section_surjective J V S hS hl

theorem integral_affine_H_one_eq_zero (V : X.Opens) [Nonempty V]
    (hV : IsAffineOpen V) (x : (F).H' 1 V) : x = 0 :=
  (integral_affine_H_one_vanishes X V hV).allEq x 0

end
end PaperIIClean.Manuscript.AffineVanishing
#print axioms PaperIIClean.Manuscript.AffineVanishing.integral_affine_H_one_vanishes
#print axioms PaperIIClean.Manuscript.AffineVanishing.integral_affine_H_one_eq_zero

/-! Compatibility of the actual scalar action with the canonical
degree-zero section equivalence and the connecting homomorphism.
No arbitrary scalar action is transported to the derived group. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TopologicalSpace PaperIIClean.Manuscript.AffineVanishing
noncomputable section
universe uScalarGenus
section TargetNaturality
variable (X : Scheme.{uScalarGenus})
local notation "F" => schemeAdditiveStructureSheaf X
local notation "J" => Opens.grothendieckTopology X
local instance scalarGenusHasExt :
    HasExt.{uScalarGenus} (Sheaf J AddCommGrpCat.{uScalarGenus}) :=
  hasExt_of_enoughInjectives _

set_option backward.isDefEq.respectTransparency false in
theorem degree_zero_scalar_section (U : X.Opens) (c : Γ(X,⊤))
    (x : (F).H' 0 U) :
    degreeZeroSectionAddEquiv J F U
      (x.comp (Ext.mk₀ (structureSheafScalarEnd X c)) (add_zero 0)) =
        (show ↥(X.presheaf.obj (op U)) from scalarSectionAt X c U) *
          (show ↥(X.presheaf.obj (op U)) from degreeZeroSectionAddEquiv J F U x) := by
  change Ext (freeYonedaSheaf J U) F 0 at x
  have h : Ext.addEquiv₀ (x.comp (Ext.mk₀ (structureSheafScalarEnd X c)) (add_zero 0)) =
      Ext.addEquiv₀ x ≫ structureSheafScalarEnd X c := by
    apply (Ext.mk₀_bijective (freeYonedaSheaf J U) F).1
    rw [Ext.mk₀_addEquiv₀_apply,← Ext.mk₀_comp_mk₀,Ext.mk₀_addEquiv₀_apply]
  change (freeYonedaSectionEquiv J F U (Ext.addEquiv₀
    (x.comp (Ext.mk₀ (structureSheafScalarEnd X c)) (add_zero 0)))) = _
  rw [h,free_yoneda_section_target_natural]
  first
  | exact structure_sheaf_scalar_end_app X c U
      (degreeZeroSectionAddEquiv J F U x)
  | rfl
  | simp [structureSheafScalarEnd, degreeZeroSectionAddEquiv,
      schemeAdditiveStructureSheaf]

set_option backward.isDefEq.respectTransparency false in
theorem degree_zero_inverse_scalar_section (U : X.Opens) (c : Γ(X,⊤))
    (b : Γ(X,U)) :
    (degreeZeroSectionAddEquiv J F U).symm (scalarSectionAt X c U * b) =
      ((degreeZeroSectionAddEquiv J F U).symm b).comp
        (Ext.mk₀ (structureSheafScalarEnd X c)) (add_zero 0) := by
  apply (degreeZeroSectionAddEquiv J F U).injective
  rw [AddEquiv.apply_symm_apply,degree_zero_scalar_section,AddEquiv.apply_symm_apply]

variable {L : Type uScalarGenus} [Field L]
variable (k : L →+* Γ(X,⊤))

set_option backward.isDefEq.respectTransparency false in
theorem mayer_vietoris_actual_scalar_natural
    (S : (Opens.grothendieckTopology X).MayerVietorisSquare) (c : L) (x : (F).H' 0 S.X₁) :
    letI : Module L ((F).H' 0 S.X₁) := actualCohomologyModule X k S.X₁ 0
    letI : Module L ((F).H' 1 S.X₄) := actualCohomologyModule X k S.X₄ 1
    S.δ F 0 1 (by decide) (c • x) = c • S.δ F 0 1 (by decide) x := by
  change S.shortComplex_shortExact.extClass.comp
      (x.comp (Ext.mk₀ (structureSheafScalarEnd X (k c))) (add_zero 0)) (by decide) =
    (S.shortComplex_shortExact.extClass.comp x (by decide)).comp
      (Ext.mk₀ (structureSheafScalarEnd X (k c))) (add_zero 1)
  exact (Ext.comp_assoc_of_third_deg_zero S.shortComplex_shortExact.extClass
    x (Ext.mk₀ (structureSheafScalarEnd X (k c))) (by decide)).symm

end TargetNaturality

section CurveGenus
variable (L : Type uScalarGenus) [Field L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "Jc" => Opens.grothendieckTopology (Xc)
local notation "F" => curveAdditiveStructureSheaf L N g xi hd
local notation "S" => curveMayerVietorisSquare L N g xi hd
local notation "i0" => curveAffineChartInclusion L N g xi hd
local notation "i1" => curveInfinityChartInclusion L N g xi hd
local notation "U0" => i0 ''ᵁ ⊤
local notation "U1" => i1 ''ᵁ ⊤
local notation "i01" => affineOverlapInclusion L N xi ≫ i0
local notation "U01" => i01 ''ᵁ ⊤
local notation "R01" => Γ(Xc,U01)
local instance actualCurveHasExt :
    HasExt.{uScalarGenus} (Sheaf Jc AddCommGrpCat.{uScalarGenus}) :=
  hasExt_of_enoughInjectives _
local instance actualCurveOverlapAlgebra : Algebra L R01 :=
  transportedSectionAlgebra L (curveOverlapSectionIso L N g xi hd)

variable [AlgebraicGeometry.IsIntegral (gluedQuotientCurve L N g xi hd)]

set_option backward.isDefEq.respectTransparency false in
theorem curve_actual_affine_vanishing
    [Nonempty U0] [Nonempty U1] :
    Subsingleton ((F).H' 1 (S).X₂) ∧ Subsingleton ((F).H' 1 (S).X₃) := by
  have h := curve_affine_cover_acyclic_prerequisites L N g xi hd
  have h0 : IsAffineOpen U0 := by rw [Scheme.Hom.image_top_eq_opensRange]; exact h.1
  have h1 : IsAffineOpen U1 := by rw [Scheme.Hom.image_top_eq_opensRange]; exact h.2.1
  exact ⟨integral_affine_H_one_vanishes (Xc) U0 h0,
    integral_affine_H_one_vanishes (Xc) U1 h1⟩

/- The overlap coefficient map is an actual ring homomorphism,
not a metavariable inferred through the large glued-scheme type. -/
def curveOverlapCoefficient : L →+* R01 :=
  (curveOverlapSectionIso L N g xi hd).inv.hom.comp
    (algebraMap L (affineOverlapRing L N xi))

set_option backward.isDefEq.respectTransparency false in
theorem curve_overlap_coefficient_smul (c : L) (b : R01) :
    (c • b : R01) = curveOverlapCoefficient L N g xi hd c * b :=
  rfl

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem curve_section_boundary_actual_scalar
    (k : L →+* Γ(Xc,⊤))
    (hcoeff : ∀ c : L, scalarSectionAt (Xc) (k c) U01 =
      curveOverlapCoefficient L N g xi hd c)
    (c : L) (b : R01) :
    curveSectionBoundary L N g xi hd (curveOverlapCoefficient L N g xi hd c * b) =
      (curveSectionBoundary L N g xi hd b).comp
        (Ext.mk₀ (structureSheafScalarEnd (Xc) (k c))) (add_zero 1) := by
  let E := degreeZeroSectionAddEquiv Jc F U01
  let D := GrothendieckTopology.MayerVietorisSquare.δ (S) (F) 0 1 (Nat.zero_add 1)
  have hmul : curveOverlapCoefficient L N g xi hd c * b =
      scalarSectionAt (Xc) (k c) U01 * b :=
    congrArg (fun z : R01 => z * b) (hcoeff c).symm
  have hE : E.symm (curveOverlapCoefficient L N g xi hd c * b) =
      (E.symm b).comp (Ext.mk₀ (structureSheafScalarEnd (Xc) (k c))) (add_zero 0) :=
    (congrArg E.symm hmul).trans (degree_zero_inverse_scalar_section (Xc) U01 (k c) b)
  change D (E.symm (curveOverlapCoefficient L N g xi hd c * b)) =
    (D (E.symm b)).comp (Ext.mk₀ (structureSheafScalarEnd (Xc) (k c))) (add_zero 1)
  calc
    D (E.symm (curveOverlapCoefficient L N g xi hd c * b)) =
        D ((E.symm b).comp (Ext.mk₀ (structureSheafScalarEnd (Xc) (k c))) (add_zero 0)) :=
      congrArg (fun x : (F).H' 0 U01 => D x) hE
    _ = (D (E.symm b)).comp (Ext.mk₀ (structureSheafScalarEnd (Xc) (k c))) (add_zero 1) :=
      (Ext.comp_assoc_of_third_deg_zero (S).shortComplex_shortExact.extClass
        (E.symm b) (Ext.mk₀ (structureSheafScalarEnd (Xc) (k c))) (add_zero 1)).symm

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem curve_actual_derived_genus
    [Nonempty U0] [Nonempty U1]
    (k : L →+* Γ(Xc,⊤))
    (hcoeff : ∀ c : L, scalarSectionAt (Xc) (k c) U01 =
      curveOverlapCoefficient L N g xi hd c) :
    @Module.finrank L ((F).H' 1 (S).X₄) _ _
      (actualCohomologyModule (Xc) k (S).X₄ 1) = g := by
  letI : Module L ((F).H' 1 (S).X₄) := actualCohomologyModule (Xc) k (S).X₄ 1
  obtain ⟨h0,h1⟩ := curve_actual_affine_vanishing L N g xi hd
  refine curve_derived_finrank_of_affine_vanishing L N g xi hd h0 h1 ?_
  intro c b
  change curveSectionBoundary L N g xi hd (c • b) =
    (curveSectionBoundary L N g xi hd b).comp
      (Ext.mk₀ (structureSheafScalarEnd (Xc) (k c))) (add_zero 1)
  rw [curve_overlap_coefficient_smul L N g xi hd c b]
  exact curve_section_boundary_actual_scalar L N g xi hd k hcoeff c b

end CurveGenus
end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.degree_zero_scalar_section
#print axioms PaperIIClean.Manuscript.ToricGeometry.mayer_vietoris_actual_scalar_natural
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_actual_affine_vanishing
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_section_boundary_actual_scalar
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_actual_derived_genus

/-! Diagnostic: identify any synthetic recovery term in the theorem
type or proof; strict audit remains unchanged. -/
set_option pp.sorrySource true in
run_cmd Lean.Elab.Command.liftTermElabM do
  for n in [``PaperIIClean.Manuscript.ToricGeometry.curve_section_boundary_actual_scalar,
      ``PaperIIClean.Manuscript.ToricGeometry.curve_actual_derived_genus] do
    let ci ← Lean.getConstInfo n
    Lean.Meta.forEachSorryM ci.type fun e => do
      Lean.logInfo m!"GENUSAUDIT TYPE {n}: {← Lean.Meta.ppExpr e}; raw: {repr e}"
    if let some v := ci.value? then
      Lean.Meta.forEachSorryM v fun e => do
        Lean.logInfo m!"GENUSAUDIT PROOF {n}: {← Lean.Meta.ppExpr e}"


/-! A squarefree nonconstant branch polynomial is not a square in
the fraction field of its polynomial base ring. Use integral closure
and Gauss's lemma to prove that the actual coordinate algebra is a
domain, rather than postulating its integrality. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

set_option backward.isDefEq.respectTransparency false in
theorem squarefree_nonunit_not_fraction_square (b : R)
    (hb : Squarefree b) (hu : ¬ IsUnit b)
    (y : FractionRing R) :
    y^2 ≠ algebraMap R (FractionRing R) b := by
  intro hy
  have hi : IsIntegral R y := by
    refine ⟨(X^2 - C b : Polynomial R),monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0),?_⟩
    simp [hy]
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp
    (inferInstance : IsIntegrallyClosed R) hi
  have he : a*a = b := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul,ha,← pow_two,hy]
  have hua : IsUnit a := hb a (by rw [he])
  apply hu
  rw [← he]
  exact hua.mul hua

set_option backward.isDefEq.respectTransparency false in
theorem quadratic_branch_irreducible (b : R) (hb : Squarefree b) (hu : ¬ IsUnit b) :
    Irreducible (X^2 - C b : Polynomial R) := by
  let K := FractionRing R
  let P : Polynomial R := X^2 - C b
  have hm : P.Monic := monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := K)).mpr
  let Q : Polynomial K := P.map (algebraMap R K)
  change Irreducible Q
  have hQ : Q = X^2 - C (algebraMap R K b) := by simp [Q,P]
  have hd : Q.natDegree = 2 := by rw [hQ]; compute_degree!
  have hn : Q ≠ 0 := by intro h; rw [h] at hd; simp at hd
  have hnu : ¬ IsUnit Q := by
    intro h
    have hz := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
  apply (Polynomial.irreducible_iff_lt_natDegree_lt hn hnu).mpr
  intro q hq hdeg hdiv
  have hq1 : q.natDegree = 1 := by
    rw [hd] at hdeg
    simp only [Finset.mem_Ioc] at hdeg
    omega
  let y : K := -(q.coeff 0)
  have hqr : q.eval y = 0 := by
    calc
      q.eval y = (X + C (q.coeff 0)).eval y :=
        congrArg (fun p : Polynomial K => p.eval y) (hq.eq_X_add_C hq1)
      _ = 0 := by
        simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,y]
        exact neg_add_cancel _
  obtain ⟨v,hv⟩ := hdiv
  have he := congrArg (fun p : Polynomial K => p.eval y) hv
  change Q.eval y = (q*v).eval y at he
  rw [Polynomial.eval_mul,hqr,zero_mul,hQ] at he
  have hs : y^2 = algebraMap R K b := by
    apply sub_eq_zero.mp
    simpa only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] using he
  exact squarefree_nonunit_not_fraction_square b hb hu y hs

variable (L : Type*) [Field L]

theorem affine_coordinate_isDomain_of_separable (N : ℕ) (xi : ℚ)
    (hsep : (Module42.manuscriptBranch L N xi).Separable)
    (hpos : 0 < (Module42.manuscriptBranch L N xi).natDegree) :
    IsDomain (affineCoordinateRing L N xi) := by
  have hu : ¬ IsUnit (Module42.manuscriptBranch L N xi) := by
    intro h
    have he := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
  exact AdjoinRoot.isDomain_of_prime
    (quadratic_branch_irreducible _ hsep.squarefree hu).prime

theorem infinity_coordinate_isDomain_of_separable (N : ℕ) (xi : ℚ)
    (hsep : (infinityBranch (L := L) N xi).Separable)
    (hpos : 0 < (infinityBranch (L := L) N xi).natDegree) :
    IsDomain (infinityCoordinateRing L N xi) := by
  have hu : ¬ IsUnit (infinityBranch (L := L) N xi) := by
    intro h
    have he := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
  exact AdjoinRoot.isDomain_of_prime
    (quadratic_branch_irreducible _ hsep.squarefree hu).prime

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.squarefree_nonunit_not_fraction_square
#print axioms PaperIIClean.Manuscript.ToricGeometry.quadratic_branch_irreducible
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_coordinate_isDomain_of_separable
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_coordinate_isDomain_of_separable

/-! Apply the previously proved valuation-ring extension to the
actual glued curves. The normality of the actual chart rings and
the compatibility over the base are still exposed prerequisites. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
open TopologicalSpace
universe uOldGlobal
variable (L : Type uOldGlobal) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
local notation "Xn" => gluedQuotientCurve L (n*(2*k+1)) g xi hd
local notation "Yn" => gluedQuotientCurve L n h xi he
local notation "i0" => curveAffineChartInclusion L (n*(2*k+1)) g xi hd
local notation "i1" => curveInfinityChartInclusion L (n*(2*k+1)) g xi hd
local notation "U0" => i0 ''ᵁ ⊤
local notation "U1" => i1 ''ᵁ ⊤
local notation "sX" => gluedCurveStructure L (n*(2*k+1)) g xi hd
local notation "sY" => gluedCurveStructure L n h xi he

variable [AlgebraicGeometry.IsIntegral (gluedQuotientCurve L (n*(2*k+1)) g xi hd)]
variable [AlgebraicGeometry.Scheme.IsSeparated (gluedQuotientCurve L n h xi he)]
variable [IsDedekindDomain ((gluedQuotientCurve L (n*(2*k+1)) g xi hd).presheaf.obj (op ((curveAffineChartInclusion L (n*(2*k+1)) g xi hd) ''ᵁ ⊤)))]
variable [IsDedekindDomain ((gluedQuotientCurve L (n*(2*k+1)) g xi hd).presheaf.obj (op ((curveInfinityChartInclusion L (n*(2*k+1)) g xi hd) ''ᵁ ⊤)))]

set_option backward.isDefEq.respectTransparency false in
def oldDenominatorGlobalMapOfDedekind
    (hdense : Dense ((U0 : (Xn).Opens) : Set Xn))
    (hf : (oldDenominatorPartialMap L n k g h xi hd he hdense).toRationalMap.fromFunctionField ≫ sY =
      (Xn).fromSpecStalk (genericPoint Xn) ≫ sX) : Xn ⟶ Yn := by
  letI : IsProper sY := glued_curve_absolute_proper L n h xi he
  have hA := curve_affine_cover_acyclic_prerequisites L (n*(2*k+1)) g xi hd
  have h0 : IsAffineOpen U0 := by rw [Scheme.Hom.image_top_eq_opensRange]; exact hA.1
  have h1 : IsAffineOpen U1 := by rw [Scheme.Hom.image_top_eq_opensRange]; exact hA.2.1
  exact globalizeRationalMap sX sY
    (oldDenominatorPartialMap L n k g h xi hd he hdense).toRationalMap hf
    (valuation_stalks_of_dedekind_two_cover (Xn) U0 U1 h0 h1
      (curve_actual_open_cover L (n*(2*k+1)) g xi hd))

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.oldDenominatorGlobalMapOfDedekind



/-! The two integral charts have an actual nonempty intersection.
This closes the global integrality obligation by irreducibility of the
dense overlap and reducedness on the given open cover. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
noncomputable section
universe uIntegralCurve

theorem squarefree_reverse_positive {L : Type*} [Field L]
    (F : Polynomial L) (hs : Squarefree F) (hd : 2 ≤ F.natDegree) :
    0 < F.reverse.natDegree := by
  by_contra hn
  have hz : F.reverse.natDegree = 0 := by omega
  have ht := F.natDegree_eq_reverse_natDegree_add_natTrailingDegree
  have htr : 2 ≤ F.natTrailingDegree := by omega
  have hdiv : X^2 ∣ F := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  have hu : IsUnit (X : Polynomial L) := hs X (by simpa only [pow_two] using hdiv)
  have hdX := Polynomial.natDegree_eq_zero_of_isUnit hu
  simp at hdX

variable (L : Type uIntegralCurve) [Field L] [CharZero L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "A0" => affineCoordinateRing L N xi
local notation "A1" => infinityCoordinateRing L N xi
local notation "A" => affineOverlapRing L N xi
local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "i0" => curveAffineChartInclusion L N g xi hd
local notation "i1" => curveInfinityChartInclusion L N g xi hd
local notation "i01" => affineOverlapInclusion L N xi ≫ i0
local notation "U0" => i0 ''ᵁ ⊤
local notation "U1" => i1 ''ᵁ ⊤
local notation "U01" => i01 ''ᵁ ⊤

theorem affine_base_coordinate_nonzero :
    affineBaseCoordinate L N xi ≠ 0 := by
  have hm := branchEquation_monic L N xi
  have hdeg : 0 < (branchEquation L N xi).degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,branchEquation_degree]
    decide
  intro hz
  have h := (AdjoinRoot.of.injective_of_monic_of_degree_pos hm hdeg)
    (show AdjoinRoot.of (branchEquation L N xi) X =
      AdjoinRoot.of (branchEquation L N xi) 0 by simpa [affineBaseCoordinate] using hz)
  exact Polynomial.X_ne_zero h

set_option backward.isDefEq.respectTransparency false in
include hd in
theorem glued_curve_integral_charts
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    IsDomain A0 ∧ IsDomain A1 ∧ IsDomain A := by
  have hp : 0 < (Module42.manuscriptBranch L N xi).natDegree := by omega
  haveI h0 := affine_coordinate_isDomain_of_separable L N xi hsep hp
  have hrev : (infinityBranch (L := L) N xi).Separable :=
    polynomial_reverse_separable _ hsep
  have hpos : 0 < (infinityBranch (L := L) N xi).natDegree :=
    squarefree_reverse_positive _ hsep.squarefree (by omega)
  exact ⟨h0,infinity_coordinate_isDomain_of_separable L N xi hrev hpos,
    Localization.Away.isDomain (affine_base_coordinate_nonzero L N xi)⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem glued_curve_integral
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    IsIntegral Xc := by
  obtain ⟨h0,h1,h01⟩ := glued_curve_integral_charts L N g xi hd hsep
  letI : IsDomain A0 := h0
  letI : IsDomain A1 := h1
  letI : IsDomain A := h01
  haveI hred : AlgebraicGeometry.IsReduced Xc := by
    apply (AlgebraicGeometry.IsReduced.iff_of_openCover Xc
      (quotientCurveGlueData L N g xi hd).openCover).mpr
    rintro ⟨b⟩
    cases b
    · change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of A0))
      infer_instance
    · change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of A1))
      infer_instance
  have hI0 : IsIrreducible (U0 : Set Xc) := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    change IsIrreducible (Set.range i0)
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image i0 (i0).continuous.continuousOn
  have hI1 : IsIrreducible (U1 : Set Xc) := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    change IsIrreducible (Set.range i1)
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image i1 (i1).continuous.continuousOn
  have hI01 : IsIrreducible (U01 : Set Xc) := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    change IsIrreducible (Set.range i01)
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image i01 (i01).continuous.continuousOn
  have hinter : (U01 : Set Xc) = (U0 : Set Xc) ∩ (U1 : Set Xc) := by
    rw [curve_actual_open_intersection]
    rfl
  have hsub0 : (U0 : Set Xc) ⊆ closure (U01 : Set Xc) := by
    rw [hinter]
    exact subset_closure_inter_of_isPreirreducible_of_isOpen hI0.isPreirreducible U1.2
      (hinter ▸ hI01.nonempty)
  have hsub1 : (U1 : Set Xc) ⊆ closure (U01 : Set Xc) := by
    rw [hinter,Set.inter_comm]
    apply subset_closure_inter_of_isPreirreducible_of_isOpen hI1.isPreirreducible U0.2
    change ((U1 : Set Xc) ∩ (U0 : Set Xc)).Nonempty
    rw [Set.inter_comm, ← hinter]
    exact hI01.nonempty
  have hc : closure (U01 : Set Xc) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    intro x hx
    have hx' : x ∈ U0 ⊔ U1 := by rw [curve_actual_open_cover]; trivial
    rcases hx' with hx' | hx'
    · exact hsub0 hx'
    · exact hsub1 hx'
  have hUniv : IsIrreducible (Set.univ : Set Xc) := by
    rw [← hc]
    exact hI01.closure
  letI : IrreducibleSpace Xc := (irreducibleSpace_def Xc).mpr hUniv
  exact isIntegral_of_irreducibleSpace_of_isReduced Xc

set_option backward.isDefEq.respectTransparency false in
theorem glued_curve_nonempty_charts
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    Nonempty U0 ∧ Nonempty U1 := by
  obtain ⟨h0,h1,_⟩ := glued_curve_integral_charts L N g xi hd hsep
  letI : IsDomain A0 := h0
  letI : IsDomain A1 := h1
  obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of A0)))
  obtain ⟨y⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of A1)))
  have hx : i0 x ∈ U0 := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact ⟨x,rfl⟩
  have hy : i1 y ∈ U1 := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact ⟨y,rfl⟩
  exact ⟨⟨⟨i0 x,hx⟩⟩,⟨⟨i1 y,hy⟩⟩⟩

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_curve_integral_charts
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_curve_integral
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_curve_nonempty_charts

/-! The scalar map is the structural pullback from Spec L. Its
restriction to any affine chart equals the scalar map determined by
the actual chart morphism. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
noncomputable section
universe uStructureScalar
variable {L : Type uStructureScalar} [Field L]
variable {X : Scheme.{uStructureScalar}} {R : CommRingCat.{uStructureScalar}}
variable (s : X ⟶ Spec (CommRingCat.of L))

def structuralCoefficient : L →+* Γ(X,⊤) :=
  s.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom

set_option backward.isDefEq.respectTransparency false in
theorem structural_coefficient_affine (f : Spec R ⟶ X) [IsOpenImmersion f]
    (a : CommRingCat.of L ⟶ R) (hf : f ≫ s = Spec.map a) (c : L) :
    (affineOpenSectionIso f).hom
      (scalarSectionAt X (structuralCoefficient s c) (f ''ᵁ ⊤)) = a c := by
  have he : X.presheaf.map (homOfLE le_top : f ''ᵁ ⊤ ⟶ ⊤).op ≫
      (affineOpenSectionIso f).hom =
      f.appTop ≫ (Scheme.ΓSpecIso R).hom := by
    rw [affine_open_section_hom,← Category.assoc,Scheme.Hom.map_appLE]
    congr 1
  have h : (Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ s.appTop ≫
      f.appTop ≫ (Scheme.ΓSpecIso R).hom = a := by
    rw [← Scheme.Hom.comp_appTop_assoc,hf,Scheme.ΓSpecIso_naturality]
    simp
  have hec := ConcreteCategory.congr_hom he (structuralCoefficient s c)
  have hc := ConcreteCategory.congr_hom h c
  exact hec.trans hc

variable (L) (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "i0" => curveAffineChartInclusion L N g xi hd
local notation "i01" => affineOverlapInclusion L N xi ≫ i0
local notation "U01" => i01 ''ᵁ ⊤
local notation "sC" => gluedCurveStructure L N g xi hd

set_option backward.isDefEq.respectTransparency false in
theorem curve_overlap_structure :
    i01 ≫ sC = Spec.map (CommRingCat.ofHom
      (algebraMap L (affineOverlapRing L N xi))) := by
  rw [Category.assoc]
  change affineOverlapInclusion L N xi ≫
    ((quotientCurveGlueData L N g xi hd).ι (ULift.up false) ≫ sC) = _
  rw [glued_curve_structure_left]
  simp only [affineOverlapInclusion,affineCoverMap,baseAffineStructure,
    ← Spec.map_comp,← CommRingCat.ofHom_comp,Category.assoc]
  congr 1

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem curve_structural_coefficient_compatibility (c : L) :
    scalarSectionAt (Xc) (structuralCoefficient sC c) U01 =
      curveOverlapCoefficient L N g xi hd c := by
  let e := curveOverlapSectionIso L N g xi hd
  have he : Function.Injective e.hom := by
    intro a b hab
    have h := congrArg (fun z => e.inv z) hab
    simpa only [Iso.hom_inv_id_apply] using h
  apply he
  change e.hom (scalarSectionAt (Xc) (structuralCoefficient sC c) U01) =
    e.hom (e.inv (algebraMap L (affineOverlapRing L N xi) c))
  rw [Iso.inv_hom_id_apply]
  exact structural_coefficient_affine sC i01 _ (curve_overlap_structure L N g xi hd) c

variable [CharZero L]
local notation "Jc" => Opens.grothendieckTopology (Xc)
local notation "F" => curveAdditiveStructureSheaf L N g xi hd
local notation "S" => curveMayerVietorisSquare L N g xi hd
local instance structuralGenusHasExt :
    HasExt.{uStructureScalar} (Sheaf Jc AddCommGrpCat.{uStructureScalar}) :=
  hasExt_of_enoughInjectives _

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem glued_curve_geometric_genus
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    @Module.finrank L ((F).H' 1 (S).X₄) _ _
      (actualCohomologyModule (Xc) (structuralCoefficient sC) (S).X₄ 1) = g := by
  letI : IsIntegral Xc := glued_curve_integral L N g xi hd hsep
  obtain ⟨h0,h1⟩ := glued_curve_nonempty_charts L N g xi hd hsep
  letI := h0
  letI := h1
  exact curve_actual_derived_genus L N g xi hd (structuralCoefficient sC)
    (curve_structural_coefficient_compatibility L N g xi hd)

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.structural_coefficient_affine
#print axioms PaperIIClean.Manuscript.ToricGeometry.curve_structural_coefficient_compatibility
#print axioms PaperIIClean.Manuscript.ToricGeometry.glued_curve_geometric_genus

/-! Normality of a squarefree quadratic extension. The reduced
denominator calculation is the key arithmetic step: if b y^2 is
integral in Frac(R), squarefreeness of b forces y to lie in R. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable [IsIntegrallyClosed R]

set_option backward.isDefEq.respectTransparency false in
theorem squarefree_fraction_coefficient_integral (b : R) (hb : Squarefree b)
    (y : FractionRing R) (hy : IsIntegral R (algebraMap R (FractionRing R) b * y^2)) :
    ∃ a : R, algebraMap R (FractionRing R) a = y := by
  let K := FractionRing R
  let a := IsFractionRing.num R y
  let d : R := IsFractionRing.den R y
  have hd : algebraMap R K d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den R y).2
  have hfrac : algebraMap R K a / algebraMap R K d = y :=
    IsFractionRing.mk'_num_den' R y
  obtain ⟨c,hc⟩ := (isIntegrallyClosed_iff K).mp
    (inferInstance : IsIntegrallyClosed R) hy
  have he : b*a^2 = d^2*c := by
    apply IsFractionRing.injective R K
    simp only [map_mul, map_pow]
    change algebraMap R K b * (algebraMap R K a)^2 =
      (algebraMap R K d)^2 * algebraMap R K c
    have hc' : algebraMap R K c = algebraMap R K b * y^2 := hc
    have ha : algebraMap R K a = y * algebraMap R K d :=
      (div_eq_iff hd).mp hfrac
    rw [hc', ha, mul_pow]
    calc
      algebraMap R K b * (y^2 * (algebraMap R K d)^2) =
          algebraMap R K b * ((algebraMap R K d)^2 * y^2) :=
        congrArg (fun z : K => algebraMap R K b * z)
          (mul_comm (y^2) ((algebraMap R K d)^2))
      _ = (algebraMap R K d)^2 * (algebraMap R K b * y^2) :=
        mul_left_comm (algebraMap R K b) ((algebraMap R K d)^2) (y^2)
  have hdiv : d^2 ∣ b*a^2 := ⟨c,he⟩
  have hrel : IsRelPrime (d^2) (a^2) :=
    (IsFractionRing.num_den_reduced R y).symm.pow
  have hdb : d^2 ∣ b := hrel.dvd_of_dvd_mul_right hdiv
  have hu : IsUnit d := hb d (by simpa only [pow_two] using hdb)
  exact IsFractionRing.isInteger_of_isUnit_den hu

/- The quadratic coordinate embedding, including injectivity, is
proved directly with the already certified rank-two power basis. -/
variable (b : R)
local notation "P" => (X^2 - C b : Polynomial R)
local notation "A" => AdjoinRoot P
local notation "K" => FractionRing R
local notation "Q" => QuadraticAlgebra K (algebraMap R K b) 0

def quadraticFractionEmbedding : A →+* Q :=
  AdjoinRoot.lift (algebraMap R Q) (⟨0,1⟩ : Q) (by
    simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C]
    apply sub_eq_zero.mpr
    rw [IsScalarTower.algebraMap_apply R K Q]
    ext <;> simp [pow_two])

set_option backward.isDefEq.respectTransparency false in
theorem quadratic_fraction_embedding_coordinates (a d : R) :
    quadraticFractionEmbedding b (AdjoinRoot.of P a + AdjoinRoot.of P d * AdjoinRoot.root P) =
      (⟨algebraMap R K a,algebraMap R K d⟩ : Q) := by
  rw [map_add,map_mul,quadraticFractionEmbedding,AdjoinRoot.lift_of,AdjoinRoot.lift_of,
    AdjoinRoot.lift_root]
  simp only [IsScalarTower.algebraMap_apply R K Q]
  ext <;> simp

set_option backward.isDefEq.respectTransparency false in
theorem quadratic_fraction_embedding_injective :
    Function.Injective (quadraticFractionEmbedding b) := by
  intro x y hxy
  have hm : (P).Monic := monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  have hd : (P).natDegree = 2 := by compute_degree!
  obtain ⟨a,c,hx⟩ := quadratic_power_basis_decomposition P hm hd x
  obtain ⟨d,e,hy⟩ := quadratic_power_basis_decomposition P hm hd y
  simp only [AdjoinRoot.algebraMap_eq] at hx hy
  rw [hx,hy] at hxy ⊢
  change quadraticFractionEmbedding b (AdjoinRoot.of P a + AdjoinRoot.of P c * AdjoinRoot.root P) =
    quadraticFractionEmbedding b (AdjoinRoot.of P d + AdjoinRoot.of P e * AdjoinRoot.root P) at hxy
  rw [quadratic_fraction_embedding_coordinates,quadratic_fraction_embedding_coordinates] at hxy
  have ha := IsFractionRing.injective R K (congrArg QuadraticAlgebra.re hxy)
  have hc := IsFractionRing.injective R K (congrArg QuadraticAlgebra.im hxy)
  rw [ha,hc]

/- Any integral element of the quadratic fraction algebra has
integral coefficients. The trace gives the real coefficient since
2 is invertible; norm then gives the squarefree denominator test. -/
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
theorem quadratic_integral_coefficients
    (hb : Squarefree b) (h2 : IsUnit (2 : R)) (z : Q)
    (hz : IsIntegral R z) :
    ∃ a d : R, (⟨algebraMap R K a,algebraMap R K d⟩ : Q) = z := by
  let conj : Q →+* Q :=
    { toFun := star
      map_zero' := star_zero Q
      map_one' := star_one Q
      map_add' := star_add
      map_mul' := fun x y => by rw [star_mul,mul_comm] }
  have hcomm : conj.comp (algebraMap R Q) = algebraMap R Q := by
    apply RingHom.ext
    intro r
    change star (algebraMap R Q r) = algebraMap R Q r
    rw [IsScalarTower.algebraMap_apply R K Q]
    ext <;> simp
  have hzstar : IsIntegral R (star z) := by
    have h := (show (algebraMap R Q).IsIntegralElem z from hz).map conj
    rw [hcomm] at h
    exact h
  have htQ : IsIntegral R (algebraMap K Q (QuadraticAlgebra.trace z)) := by
    rw [QuadraticAlgebra.algebraMap_trace_eq_add_star]
    exact hz.add hzstar
  have hnQ : IsIntegral R (algebraMap K Q (QuadraticAlgebra.norm z)) := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact hz.mul hzstar
  have hinj : Function.Injective (algebraMap K Q) := by
    intro x y hxy
    simpa using congrArg QuadraticAlgebra.re hxy
  have ht : IsIntegral R (QuadraticAlgebra.trace z) :=
    IsIntegral.tower_bot hinj htQ
  have hn : IsIntegral R (QuadraticAlgebra.norm z) :=
    IsIntegral.tower_bot hinj hnQ
  obtain ⟨u,hu⟩ := h2
  have htr : QuadraticAlgebra.trace z = (2 : K)*z.re := by simp [QuadraticAlgebra.trace_def]
  have hinv : algebraMap R K (↑u⁻¹ : R) * (2 : K) = 1 := by
    rw [← map_ofNat (algebraMap R K) 2,← map_mul,← hu]
    simp
  have hscaled : IsIntegral R (algebraMap R K (↑u⁻¹ : R) * QuadraticAlgebra.trace z) :=
    (isIntegral_algebraMap (x := (↑u⁻¹ : R))).mul ht
  have hre : IsIntegral R z.re := by
    rw [htr, ← mul_assoc, hinv, one_mul] at hscaled
    exact hscaled
  have him : IsIntegral R (algebraMap R K b * z.im^2) := by
    have h := (hre.pow 2).sub hn
    convert h using 1
    rw [QuadraticAlgebra.norm_def]
    ring
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff K).mp
    (inferInstance : IsIntegrallyClosed R) hre
  obtain ⟨d,hd⟩ := squarefree_fraction_coefficient_integral b hb z.im him
  exact ⟨a,d,QuadraticAlgebra.ext ha hd⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem squarefree_quadratic_coordinate_normal
    (hb : Squarefree b) (hu : ¬ IsUnit b) (h2 : IsUnit (2 : R)) :
    letI : IsDomain A := AdjoinRoot.isDomain_of_prime
      (quadratic_branch_irreducible b hb hu).prime
    IsIntegrallyClosed A := by
  letI : IsDomain A := AdjoinRoot.isDomain_of_prime
    (quadratic_branch_irreducible b hb hu).prime
  letI : Fact (∀ y : K, y^2 ≠ algebraMap R K b + 0*y) :=
    ⟨fun y => by simpa using squarefree_nonunit_not_fraction_square b hb hu y⟩
  let φ := quadraticFractionEmbedding b
  let ψ : FractionRing A →+* Q := IsFractionRing.lift (quadratic_fraction_embedding_injective b)
  have hψ (x : A) : ψ (algebraMap A (FractionRing A) x) = φ x :=
    IsFractionRing.lift_algebraMap (quadratic_fraction_embedding_injective b) x
  have hcomp : ψ.comp (algebraMap R (FractionRing A)) = algebraMap R Q := by
    apply RingHom.ext
    intro r
    rw [RingHom.comp_apply,IsScalarTower.algebraMap_apply R A (FractionRing A),hψ]
    change quadraticFractionEmbedding b (AdjoinRoot.of P r) = algebraMap R Q r
    simp [quadraticFractionEmbedding]
  letI : Algebra.IsIntegral R A := AdjoinRoot.isIntegral_of_monic
    (monic_X_pow_sub_C b (by decide : (2 : ℕ) ≠ 0))
  apply (isIntegrallyClosed_iff (FractionRing A)).mpr
  intro x hx
  have hxR : IsIntegral R x := isIntegral_trans x hx
  have hz : IsIntegral R (ψ x) := by
    have h := (show (algebraMap R (FractionRing A)).IsIntegralElem x from hxR).map ψ
    rw [hcomp] at h
    exact h
  obtain ⟨a,d,he⟩ := quadratic_integral_coefficients b hb h2 (ψ x) hz
  refine ⟨AdjoinRoot.of P a + AdjoinRoot.of P d * AdjoinRoot.root P,?_⟩
  apply ψ.injective
  rw [hψ,quadratic_fraction_embedding_coordinates]
  exact he

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.squarefree_fraction_coefficient_integral
#print axioms PaperIIClean.Manuscript.ToricGeometry.quadratic_fraction_embedding_injective
#print axioms PaperIIClean.Manuscript.ToricGeometry.quadratic_integral_coefficients
#print axioms PaperIIClean.Manuscript.ToricGeometry.squarefree_quadratic_coordinate_normal

/-! Specialize the normality argument to both actual coordinate
rings; transfer Dedekindness across their actual section isomorphisms.
The global map still uses the verified properness/valuation criterion. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
noncomputable section
universe uNormalCharts
variable (L : Type uNormalCharts) [Field L] [CharZero L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "A0" => affineCoordinateRing L N xi
local notation "A1" => infinityCoordinateRing L N xi

theorem polynomial_two_unit : IsUnit (2 : Polynomial L) := by
  have h : IsUnit (2 : L) := isUnit_iff_ne_zero.mpr (by norm_num)
  rw [← map_ofNat (Polynomial.C : L →+* Polynomial L) 2]
  exact h.map (Polynomial.C : L →+* Polynomial L)

set_option backward.isDefEq.respectTransparency false in
include hd in
theorem affine_coordinate_dedekind
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    IsDedekindDomain A0 := by
  have hpos : 0 < (Module42.manuscriptBranch L N xi).natDegree := by omega
  have hu : ¬ IsUnit (Module42.manuscriptBranch L N xi) := by
    intro hu
    have hzero := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  letI : IsDomain A0 := affine_coordinate_isDomain_of_separable L N xi hsep hpos
  letI : IsIntegrallyClosed A0 := squarefree_quadratic_coordinate_normal
    (Module42.manuscriptBranch L N xi) hsep.squarefree hu (polynomial_two_unit L)
  letI : Module.Finite (Polynomial L) A0 := affine_double_cover_finite N xi
  exact finite_polynomial_algebra_dedekind L A0

set_option backward.isDefEq.respectTransparency false in
include hd in
theorem infinity_coordinate_dedekind
    (hsep : (Module42.manuscriptBranch L N xi).Separable) :
    IsDedekindDomain A1 := by
  let b := infinityBranch (L := L) N xi
  have hs : b.Separable := polynomial_reverse_separable _ hsep
  have hp : 0 < b.natDegree := squarefree_reverse_positive _ hsep.squarefree (by omega)
  have hu : ¬ IsUnit b := by
    intro hu
    have hzero := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  letI : IsDomain A1 := infinity_coordinate_isDomain_of_separable L N xi hs hp
  letI : IsIntegrallyClosed A1 := squarefree_quadratic_coordinate_normal b hs.squarefree hu
    (polynomial_two_unit L)
  letI : Module.Finite (Polynomial L) A1 := Module.Finite.of_basis (infinityDoubleCoverBasis L N xi)
  exact finite_polynomial_algebra_dedekind L A1

set_option backward.isDefEq.respectTransparency false in
theorem old_affine_ring_map_constants (n k : ℕ) (c : L) :
    oldAffineRingMap L n k xi (algebraMap L (affineCoordinateRing L n xi) c) =
      algebraMap L (affineCoordinateRing L (n*(2*k+1)) xi) c := by
  change oldAffineRingMap L n k xi (AdjoinRoot.of (branchEquation L n xi) (C c)) = _
  rw [oldAffineRingMap,AdjoinRoot.lift_of]
  simp [oldAffineBaseMap,Polynomial.C_comp] <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem old_affine_map_over_field (n k : ℕ) :
    oldAffineCurveMap L n k xi ≫ (affineCoverMap L n xi ≫ baseAffineStructure L) =
      affineCoverMap L (n*(2*k+1)) xi ≫ baseAffineStructure L := by
  simp only [oldAffineCurveMap,affineCoverMap,baseAffineStructure,
    ← Spec.map_comp,← CommRingCat.ofHom_comp]
  congr 1
  ext c
  exact old_affine_ring_map_constants L xi n k c

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.affine_coordinate_dedekind
#print axioms PaperIIClean.Manuscript.ToricGeometry.infinity_coordinate_dedekind
#print axioms PaperIIClean.Manuscript.ToricGeometry.old_affine_map_over_field


/-! Global old-denominator morphism on the actual integral smooth proper
curves.  Transfer Dedekindness to the section rings, prove the affine
map is over the base, and identify the restriction of its valuative
extension.  No Picard representability or reduction theorem is asserted
by these constructions. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
noncomputable section
universe uGlobalOldMap

theorem dedekind_of_ring_equivalence {R T : Type*} [CommRing R] [CommRing T]
    [IsDedekindDomain R] (e : T ≃+* R) : IsDedekindDomain T := by
  letI : IsDomain T := by
    first
    | exact e.symm.isDomain
    | exact e.injective.isDomain e.toRingHom
    | exact?
  letI : IsNoetherianRing T := isNoetherianRing_of_ringEquiv R e.symm
  letI : Ring.DimensionLEOne T := Ring.DimensionLEOne.of_ringEquiv e
  letI : IsIntegrallyClosed T := IsIntegrallyClosed.of_equiv e.symm
  exact (isDedekindDomain_iff T (FractionRing T)).mpr
    ⟨inferInstance,inferInstance,inferInstance,fun hx =>
      (isIntegrallyClosed_iff (FractionRing T)).mp inferInstance hx⟩

section ExtensionRestriction
variable {X Y S : Scheme.{uGlobalOldMap}} [IsIntegral X] [Y.IsSeparated]
variable (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]

set_option backward.isDefEq.respectTransparency false in
theorem globalize_partial_map_restrict (a : X.PartialMap Y)
    (hf : a.toRationalMap.fromFunctionField ≫ sY =
      X.fromSpecStalk (genericPoint X) ≫ sX)
    (hv : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    a.domain.ι ≫ globalizeRationalMap sX sY a.toRationalMap hf hv = a.hom := by
  let f := a.toRationalMap
  have ht : f.domain = ⊤ :=
    rational_map_domain_top_of_valuation_stalks sX sY f hf hv
  have hpre : a.domain.ι ≫ X.topIso.inv ≫ (X.isoOfEq ht.symm).hom =
      X.homOfLE a.le_domain_toRationalMap := by
    apply (cancel_mono f.domain.ι).mp
    rw [Scheme.homOfLE_ι]
    simp [Category.assoc]
  have ha := a.toPartialMap_toRationalMap_restrict
  change X.homOfLE a.le_domain_toRationalMap ≫ f.toPartialMap.hom = a.hom at ha
  unfold globalizeRationalMap
  change a.domain.ι ≫ X.topIso.inv ≫ (X.isoOfEq ht.symm).hom ≫
      f.toPartialMap.hom = a.hom
  calc
    _ = (a.domain.ι ≫ X.topIso.inv ≫ (X.isoOfEq ht.symm).hom) ≫
        f.toPartialMap.hom := by simp only [Category.assoc]
    _ = a.hom := by rw [hpre]; exact ha

set_option backward.isDefEq.respectTransparency false in
theorem partial_map_function_field_over (a : X.PartialMap Y)
    (ha : a.hom ≫ sY = a.domain.ι ≫ sX) :
    a.toRationalMap.fromFunctionField ≫ sY =
      X.fromSpecStalk (genericPoint X) ≫ sX := by
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap]
  change (a.domain.fromSpecStalkOfMem _ _) ≫ a.hom ≫ sY = _
  rw [ha,Scheme.Opens.fromSpecStalkOfMem_ι_assoc]

end ExtensionRestriction

variable (L : Type uGlobalOldMap) [Field L] [CharZero L]
variable (n k g h : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L (n*(2*k+1)) xi).natDegree = 2*g+2)
variable (he : (Module42.manuscriptBranch L n xi).natDegree = 2*h+2)
local notation "Nw" => n*(2*k+1)
local notation "Xn" => gluedQuotientCurve L (n*(2*k+1)) g xi hd
local notation "Yn" => gluedQuotientCurve L n h xi he
local notation "i0" => curveAffineChartInclusion L (n*(2*k+1)) g xi hd
local notation "i1" => curveInfinityChartInclusion L (n*(2*k+1)) g xi hd
local notation "j0" => curveAffineChartInclusion L n h xi he
local notation "U0" => i0 ''ᵁ ⊤
local notation "U1" => i1 ''ᵁ ⊤
local notation "sX" => gluedCurveStructure L (n*(2*k+1)) g xi hd
local notation "sY" => gluedCurveStructure L n h xi he

set_option backward.isDefEq.respectTransparency false in
theorem actual_old_affine_chart_dense
    (hs : (Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable) :
    Dense (U0 : Set Xn) := by
  letI : IsIntegral Xn := glued_curve_integral L (n*(2*k+1)) g xi hd hs
  obtain ⟨hn,_⟩ := glued_curve_nonempty_charts L (n*(2*k+1)) g xi hd hs
  obtain ⟨x⟩ := hn
  exact U0.2.dense ⟨x.val,x.property⟩

set_option backward.isDefEq.respectTransparency false in
theorem actual_old_partial_map_over
    (hdense : Dense (U0 : Set Xn)) :
    (oldDenominatorPartialMap L n k g h xi hd he hdense).hom ≫ sY =
      (U0).ι ≫ sX := by
  have hx : i0 ≫ sX = affineCoverMap L (n*(2*k+1)) xi ≫ baseAffineStructure L :=
    glued_curve_structure_left L (n*(2*k+1)) g xi hd
  have hy : j0 ≫ sY = affineCoverMap L n xi ≫ baseAffineStructure L :=
    glued_curve_structure_left L n h xi he
  change ((i0).isoImage ⊤).inv ≫ (Scheme.topIso _).hom ≫
      oldAffineCurveMap L n k xi ≫ j0 ≫ sY = _
  simp only [Category.assoc,hy,old_affine_map_over_field,← hx,Scheme.topIso_hom,
    Scheme.Hom.isoImage_inv_ι_assoc]

set_option maxHeartbeats 32000000 in
set_option backward.isDefEq.respectTransparency false in
theorem actual_old_denominator_morphism_exists
    (hs : (Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable) :
    ∃ f : Xn ⟶ Yn, i0 ≫ f = oldAffineCurveMap L n k xi ≫ j0 := by
  letI : IsIntegral Xn := glued_curve_integral L (n*(2*k+1)) g xi hd hs
  letI : IsProper sY := glued_curve_absolute_proper L n h xi he
  letI : (Yn).IsSeparated := by
    have ht : IsSeparated (terminal.from Yn) := by
      rw [← terminal.comp_from sY]
      infer_instance
    exact ⟨ht⟩
  letI : IsDedekindDomain (affineCoordinateRing L (n*(2*k+1)) xi) :=
    affine_coordinate_dedekind L (n*(2*k+1)) g xi hd hs
  letI : IsDedekindDomain (infinityCoordinateRing L (n*(2*k+1)) xi) :=
    infinity_coordinate_dedekind L (n*(2*k+1)) g xi hd hs
  letI : IsDedekindDomain Γ(Xn,U0) := dedekind_of_ring_equivalence
    (curveAffineSectionIso L (n*(2*k+1)) g xi hd).commRingCatIsoToRingEquiv
  letI : IsDedekindDomain Γ(Xn,U1) := dedekind_of_ring_equivalence
    (curveInfinitySectionIso L (n*(2*k+1)) g xi hd).commRingCatIsoToRingEquiv
  have hA := curve_affine_cover_acyclic_prerequisites L (n*(2*k+1)) g xi hd
  have h0 : IsAffineOpen U0 := by rw [Scheme.Hom.image_top_eq_opensRange]; exact hA.1
  have h1 : IsAffineOpen U1 := by rw [Scheme.Hom.image_top_eq_opensRange]; exact hA.2.1
  let hdense := actual_old_affine_chart_dense L n k g xi hd hs
  let a := oldDenominatorPartialMap L n k g h xi hd he hdense
  have ha : a.hom ≫ sY = a.domain.ι ≫ sX :=
    actual_old_partial_map_over L n k g h xi hd he hdense
  have hf := partial_map_function_field_over sX sY a ha
  have hv := valuation_stalks_of_dedekind_two_cover Xn U0 U1 h0 h1
    (curve_actual_open_cover L (n*(2*k+1)) g xi hd)
  let f := globalizeRationalMap sX sY a.toRationalMap hf hv
  refine ⟨f,?_⟩
  have hr := globalize_partial_map_restrict sX sY a hf hv
  change (U0).ι ≫ f = ((i0).isoImage ⊤).inv ≫ (Scheme.topIso _).hom ≫
    oldAffineCurveMap L n k xi ≫ j0 at hr
  let q := (Scheme.topIso _).inv ≫ ((i0).isoImage ⊤).hom
  have hq : q ≫ (U0).ι = i0 := by
    simp [q,Category.assoc]
  have hh := congrArg (fun t => q ≫ t) hr
  calc
    i0 ≫ f = (q ≫ (U0).ι) ≫ f := by rw [hq]
    _ = q ≫ ((U0).ι ≫ f) := Category.assoc _ _ _
    _ = oldAffineCurveMap L n k xi ≫ j0 := by
      rw [hr]
      simp only [q, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

/-- The actual map, not merely a map between the coordinate rings. -/
def actualOldDenominatorMorphism
    (hs : (Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable) : Xn ⟶ Yn :=
  (actual_old_denominator_morphism_exists L n k g h xi hd he hs).choose

theorem actual_old_denominator_morphism_affine
    (hs : (Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable) :
    i0 ≫ actualOldDenominatorMorphism L n k g h xi hd he hs =
      oldAffineCurveMap L n k xi ≫ j0 :=
  (actual_old_denominator_morphism_exists L n k g h xi hd he hs).choose_spec

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
theorem actual_old_denominator_morphism_pointed
    (hs : (Module42.manuscriptBranch L (n*(2*k+1)) xi).Separable) :
    curveBranchBasePoint L (n*(2*k+1)) g xi hd ≫
      actualOldDenominatorMorphism L n k g h xi hd he hs =
      curveBranchBasePoint L n h xi he := by
  unfold curveBranchBasePoint
  rw [Category.assoc,actual_old_denominator_morphism_affine,← Category.assoc,
    old_affine_point_scheme_compatibility]

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.dedekind_of_ring_equivalence
#print axioms PaperIIClean.Manuscript.ToricGeometry.globalize_partial_map_restrict
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_morphism_exists
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_morphism_affine
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_old_denominator_morphism_pointed


/-! The DDMM arithmetic prerequisites together with the actual
integrality and H¹ dimension of the glued curve.  This is a geometric
input package, not the DDMM reduction theorem or a Jacobian construction. -/
namespace PaperIIClean.Manuscript.ToricGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
noncomputable section
universe uDDMMGenus
variable (L : Type uDDMMGenus) [Field L] [CharZero L]
variable (N g : ℕ) (xi : ℚ)
variable (hd : (Module42.manuscriptBranch L N xi).natDegree = 2*g+2)
local notation "Xc" => gluedQuotientCurve L N g xi hd
local notation "sC" => gluedCurveStructure L N g xi hd
local notation "Jc" => Opens.grothendieckTopology (Xc)
local notation "F" => curveAdditiveStructureSheaf L N g xi hd
local notation "S" => curveMayerVietorisSquare L N g xi hd
local instance ddmmGenusHasExt :
    HasExt.{uDDMMGenus} (Sheaf Jc AddCommGrpCat.{uDDMMGenus}) := hasExt_of_enoughInjectives _

def actualCurveHOneDimension : ℕ :=
  @Module.finrank L ((F).H' 1 (S).X₄) _ _
    (actualCohomologyModule (Xc) (structuralCoefficient sC) (S).X₄ 1)

set_option maxHeartbeats 4000000 in
theorem actual_smooth_proper_integral_genus
    (hs : (Module42.manuscriptBranch L N xi).Separable) :
    IsIntegral Xc ∧ Smooth sC ∧ IsProper sC ∧
      actualCurveHOneDimension L N g xi hd = g := by
  exact ⟨glued_curve_integral L N g xi hd hs,
    glued_curve_smooth L N g xi hd hs,
    glued_curve_absolute_proper L N g xi hd,
    glued_curve_geometric_genus L N g xi hd hs⟩

end
end PaperIIClean.Manuscript.ToricGeometry
#print axioms PaperIIClean.Manuscript.ToricGeometry.actual_smooth_proper_integral_genus

namespace PaperIIClean.Module42
open Polynomial WithZero NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (z : K) (xi : ℚ)
local notation "T" => AlgebraicClosure ℚ_[p]
local notation "P" => manuscriptBranch T (p^a) xi
local notation "P₀" => manuscriptBranch ℚ_[p] (p^a) xi

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ddmm_actual_padic_curve_genus_prerequisites
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap ℚ_[p] T)))
    (hn : -WithZero.log (u (p : T)) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    (hxi : xi ≠ 0) (hxi1 : xi ≠ 1) (hN : 5 ≤ p^a)
    (hcase : (5 ≤ p ∧
      (2*(a : ℚ)+1 ≤ (padicValRat p xi : ℚ) ∨
       2*(a : ℚ)+1 ≤ (padicValRat p (1-xi) : ℚ))) ∨
      (p = 3 ∧ 2 ≤ a ∧
      (2*(a : ℚ)+2 ≤ (padicValRat p xi : ℚ) ∨
       2*(a : ℚ)+2 ≤ (padicValRat p (1-xi) : ℚ)))) :
    (P₀).Separable ∧ ∃ (g : ℕ) (hd : (P₀).natDegree = 2*g+2),
      2 ≤ g ∧ g = (p^a-1)/2 ∧
      IsIntegral (gluedQuotientCurve ℚ_[p] (p^a) g xi hd) ∧
      Smooth (gluedCurveStructure ℚ_[p] (p^a) g xi hd) ∧
      IsProper (gluedCurveStructure ℚ_[p] (p^a) g xi hd) ∧
      actualCurveHOneDimension ℚ_[p] (p^a) g xi hd = g ∧
      ∃ R : Finset T,
        (∀ y : T, (P).eval y = 0 ↔ y ∈ R) ∧ R.card = p^a+1 ∧
        (∀ C : Finset T, Module34.IsCluster u R C →
          ((Module41.allChildren u R C).filter (fun S => S.card % 2 = 1)).card ≤ 2) := by
  obtain ⟨hs,g,hd,hg,hge,hsmooth,hproper,_,R,hr,hcard,hpar⟩ :=
    ddmm_actual_padic_curve_prerequisites p a z xi u hbase hn hz ho hxi hxi1 hN hcase
  obtain ⟨hint,_,_,hgen⟩ :=
    actual_smooth_proper_integral_genus ℚ_[p] (p^a) g xi hd hs
  exact ⟨hs,g,hd,hg,hge,hint,hsmooth,hproper,hgen,R,hr,hcard,hpar⟩

end
end PaperIIClean.Module42
#print axioms PaperIIClean.Module42.ddmm_actual_padic_curve_genus_prerequisites
