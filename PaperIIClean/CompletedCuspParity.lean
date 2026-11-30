import PaperIIClean.FullBranchClosureParity
import PaperIIClean.CuspValuedCompletion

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
