import PaperIIClean.CuspDepth
import PaperIIClean.CompletedCuspParity
import PaperIIClean.LocalOrdinaryAlgebra
import PaperIIClean.RaynaudDescent
import PaperIIClean.ResidualFrobeniusDensity
import PaperIIClean.RaynaudTorsionAlgebra
import PaperIIClean.LabelledGraphTransfer
import Mathlib

/-!
Candidate batch 9, against the authoritative manuscript of 2026-11-24.
These are mathematical components, not assertions of the full geometric
or automorphic statements. All geometric and comparison hypotheses are
explicit. Initial deployment candidate; compilation and strict audit remain pending.
-/

namespace PaperIIClean.Manuscript.Batch9

/-! prop:terminal-strict-audit: actual rational p-adic valuations. -/
section TerminalDepth

theorem large_prime_depth (p a : ℕ) (xi : ℚ) (s : Bool) (e : ℚ)
    (hp : 5 ≤ p) (he : 0 < e)
    (hk : 2*(a : ℚ)+1 ≤ (padicValRat p (if s then 1-xi else xi) : ℚ)) :
    2/((p : ℚ)-1) <
      ((padicValRat p (if s then 1-xi else xi) : ℚ)-2*a+e)/2 := by
  have hp' : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hpos : 0 < (p : ℚ)-1 := by linarith
  have hb : 2/((p : ℚ)-1) ≤ (1/2 : ℚ) := by
    apply (div_le_iff₀ hpos).2
    linarith
  linarith

theorem ternary_depth (a : ℕ) (xi : ℚ) (s : Bool) (e : ℚ)
    (he : 0 < e)
    (hk : 2*(a : ℚ)+2 ≤ (padicValRat 3 (if s then 1-xi else xi) : ℚ)) :
    1 < ((padicValRat 3 (if s then 1-xi else xi) : ℚ)-2*a+e)/2 := by
  linarith

end TerminalDepth

/-! lem:GPRV-frob-convention: normalization of the inverse cyclotomic
character at geometric Frobenius and the alternating trace identity.
Identification of the geometric operator on etale cohomology with the
inverse Galois element is NOT proved here. -/
section FrobeniusConvention
variable {G E : Type*} [Group G] [Field E]

theorem inverse_cyclotomic_on_geometric (eps : G →* Eˣ)
    (arithmetic geometric : G) (h : geometric = arithmetic⁻¹)
    (q : E) (hq : (eps arithmetic : E) = q) :
    ((eps geometric : E)⁻¹) = q := by
  rw [h, map_inv]
  simpa using hq

theorem point_count_trace (q j : ℕ) (points : ℕ) (tr0 tr1 tr2 : E)
    (h0 : tr0 = 1) (h2 : tr2 = (q : E)^j)
    (hlefschetz : (points : E) = tr0-tr1+tr2) :
    tr1 = (q : E)^j+1-(points : E) := by
  rw [h0,h2] at hlefschetz
  linear_combination hlefschetz

end FrobeniusConvention

/-! thm:ternary-toric: actual completed branch polynomial arithmetic,
plus the genus threshold. DDMM and the construction of the Jacobian
are separate dependencies. -/
section Ternary
variable {K : Type*} [Field K] [NumberField K]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem ternary_genus_threshold (a : ℕ) (ha : 2 ≤ a) :
    ∃ g : ℕ, 4 ≤ g ∧ 3^a+1 = 2*g+2 := by
  obtain ⟨b,hb⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2,by omega⟩
  have h9 : 9 ≤ 3^a := by
    rw [hb,pow_add]
    have hpos : 0 < (3 : ℕ)^b := pow_pos (by decide) _
    norm_num <;> omega
  have hodd : Odd (3^a) := (show Odd (3 : ℕ) by decide).pow
  obtain ⟨g,hg⟩ := hodd
  exact ⟨g,by omega,by omega⟩

theorem ternary_branch_and_genus (a : ℕ) (s : Bool) (z : K) (x : ℚ)
    (ha : 2 ≤ a) (hz : IsPrimitiveRoot z (3^a)) (hx : x ≠ 0)
    (hk : 2*(a : ℚ)+2 ≤ (padicValRat 3 x : ℚ)) :
    Module42.CompletedClusterBound 3 a s z x ∧
      ∃ g : ℕ, 4 ≤ g ∧ 3^a+1 = 2*g+2 :=
  ⟨Module42.completed_ternary_cluster_bound a s z x hz hx hk,
    ternary_genus_threshold a ha⟩

end Ternary

/-! def:B: actual idempotent image and its complementary kernel.
The primitive idempotent has to be realized on the geometric Jacobian.
The supplied coordinate equivalence is not a proof of its existence. -/
section PrimitiveFactor
variable {E V G : Type*} [Field E] [AddCommGroup V] [Module E V]

def primitiveImage (e : Module.End E V) : Submodule E V := e.range

theorem primitive_image_invariant (rho : G → V →ₗ[E] V)
    (e : Module.End E V) (hcomm : ∀ g v, rho g (e v) = e (rho g v))
    (g : G) (v : V) (hv : v ∈ primitiveImage e) : rho g v ∈ primitiveImage e := by
  obtain ⟨x,rfl⟩ := hv
  exact ⟨rho g x,(hcomm g x).symm⟩

theorem primitive_image_fixed (e : Module.End E V) (he : e*e = e) (v : V) :
    v ∈ primitiveImage e ↔ e v = v := by
  constructor
  · rintro ⟨x,rfl⟩
    exact congrArg (fun f : Module.End E V => f x) he
  · intro h
    exact ⟨v,h⟩

end PrimitiveFactor

/-! def:DO and prop:DO. The representation and quotient are genuine
Mathlib objects. The labelled weights are a supplied function on
rank-one characters; no p-adic Hodge theory is defined by this function.
The scalar-extension exactness and geometric Raynaud quotient remain
separate obligations. -/
section OrdinaryQuotient
variable {E G V Y I : Type*} [Field E] [Group G]
  [AddCommGroup V] [Module E V] [AddCommGroup Y] [Module E Y]

def Ordinary (rho : Representation E G V) (weights : (G →* Eˣ) → I → ℤ) : Prop :=
  ∃ (q : V →ₗ[E] E) (psi : G →* Eˣ),
    Function.Surjective q ∧
    (∀ g v, q (rho g v) = (psi g : E)*q v) ∧
    ∀ i, weights psi i = 0

theorem ordinary_from_period_line (rho : Representation E G V)
    (rY : Representation E G Y) (q : V →ₗ[E] Y)
    (hq : Function.Surjective q) (heq : ∀ g v, q (rho g v) = rY g (q v))
    (e : E ≃ₗ[E] Y) (psi : G →* Eˣ)
    (hpsi : ∀ g y, rY g y = (psi g : E) • y)
    (weights : (G →* Eˣ) → I → ℤ) (hweights : ∀ i, weights psi i = 0) :
    Ordinary rho weights := by
  refine ⟨e.symm.toLinearMap.comp q,psi,?_,?_,hweights⟩
  · exact e.symm.surjective.comp hq
  · intro g v
    change e.symm (q (rho g v)) = (psi g : E)*e.symm (q v)
    rw [heq,hpsi,map_smul,smul_eq_mul]

end OrdinaryQuotient

/-! cor:B-toric: numerical factor argument on the actual supplied
semistable dimension decompositions. No Neron model is constructed. -/
section ToricFactors

theorem both_abelian_parts_zero (dJ dB dC tJ tB tC aB aC : ℕ)
    (hJ : tJ = dJ) (hd : dJ = dB+dC) (ht : tJ = tB+tC)
    (hB : dB = tB+aB) (hC : dC = tC+aC) :
    aB+aC = 0 ∧ tB = dB ∧ tC = dC := by
  refine ⟨by omega,by omega,by omega⟩

end ToricFactors

/-! cor:deep-DO: establish the arithmetic branch condition for either
of the two bounds using the actual completion and rational valuation.
The implication to ordinarity is reserved for the geometric comparison. -/
section DeepCusp
variable {K : Type*} [Field K] [NumberField K]

theorem two_cusp_branch_large (p a : ℕ) [Fact (Nat.Prime p)]
    (z : K) (xi : ℚ) (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    (hp : 5 ≤ p) (h0 : xi ≠ 0) (h1 : xi ≠ 1)
    (h : 2*(a : ℚ)+1 ≤ (padicValRat p xi : ℚ) ∨
         2*(a : ℚ)+1 ≤ (padicValRat p (1-xi) : ℚ)) :
    ∃ s : Bool, Module42.CompletedClusterBound p a s z (if s then 1-xi else xi) := by
  rcases h with h | h
  · refine ⟨false,?_⟩
    simpa using Module42.completed_deep_cluster_bound p a false z xi hz ho hp h0 h
  · refine ⟨true,?_⟩
    have hn : 1-xi ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    simpa using Module42.completed_deep_cluster_bound p a true z (1-xi) hz ho hp hn h

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem two_cusp_branch_ternary (a : ℕ) (z : K) (xi : ℚ)
    (hz : IsPrimitiveRoot z (3^a)) (h0 : xi ≠ 0) (h1 : xi ≠ 1)
    (h : 2*(a : ℚ)+2 ≤ (padicValRat 3 xi : ℚ) ∨
         2*(a : ℚ)+2 ≤ (padicValRat 3 (1-xi) : ℚ)) :
    ∃ s : Bool, Module42.CompletedClusterBound 3 a s z (if s then 1-xi else xi) := by
  rcases h with h | h
  · refine ⟨false,?_⟩
    simpa using Module42.completed_ternary_cluster_bound a false z xi hz h0 h
  · refine ⟨true,?_⟩
    have hn : 1-xi ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    simpa using Module42.completed_ternary_cluster_bound a true z (1-xi) hz hn h

end DeepCusp

/-! prop:SWcheck: residual ratio for either global ordering and its
nontriviality on the specified local subgroup. Actual identification
of the cyclotomic character and decomposition group is external. -/
section SWCheck
variable {G k : Type*} [Group G] [Field k]

theorem both_residual_ratios (delta : G →* k)
    (hvalues : ∀ g, delta g = 1 ∨ delta g = -1)
    (D : Subgroup G) (c s : G) (hs : s ∈ D)
    (hc : delta c = -1) (hlocal : delta s = -1) (h2 : (-1 : k) ≠ 1) :
    (∀ g, (1 : k)/(delta g) = delta g ∧ delta g/1 = delta g) ∧
    delta c = -1 ∧ ∃ g ∈ D, delta g ≠ 1 := by
  refine ⟨?_,hc,s,hs,?_⟩
  · intro g
    rw [one_div,div_one,Module15.sign_character_self_inverse delta hvalues g]
    exact ⟨rfl,rfl⟩
  · rw [hlocal]
    exact h2

end SWCheck

/-! cor:V-auto: unordered labelled covariant weights {0,-1} imply
parallel weight two, conditional on the existence of the attached form
and the Hodge--Tate/automorphic weight comparison. -/
section AutomorphicWeight
variable {I : Type*}

theorem parallel_weight_two_unordered (a b k : I → ℤ)
    (ha : ∀ i, a i = 0 ∨ a i = -1) (hb : ∀ i, b i = 0 ∨ b i = -1)
    (hs : ∀ i, a i+b i = -1)
    (hk : ∀ i, max (a i) (b i)-min (a i) (b i) = k i-1) :
    ∀ i, k i = 2 := by
  intro i
  obtain ⟨h0,h1⟩ | ⟨h0,h1⟩ := Module14.covariant_weight_pair (a i) (b i) (ha i) (hb i) (hs i)
  · have h := hk i
    rw [h0,h1] at h
    norm_num at h <;> omega
  · have h := hk i
    rw [h0,h1] at h
    norm_num at h <;> omega

end AutomorphicWeight

/-! prop:B-GPRV: equal trace and determinant on actual rank-two
operators give the common Frobenius polynomial. The geometric
trace/determinant comparison itself is not supplied by this lemma. -/
section Comparison
variable {E : Type*} [Field E]

theorem common_frobenius_polynomial
    (A B : (E × E) →ₗ[E] (E × E)) (H q : E)
    (hA : Module18.coordTrace A = H) (hB : Module18.coordTrace B = H)
    (dA : Module18.coordDet A = q) (dB : Module18.coordDet B = q) :
    (Module19.coordinateMatrix A).charpoly =
      (Polynomial.X : Polynomial E)^2-Polynomial.C H*Polynomial.X+Polynomial.C q ∧
    (Module19.coordinateMatrix B).charpoly =
      (Polynomial.X : Polynomial E)^2-Polynomial.C H*Polynomial.X+Polynomial.C q := by
  constructor
  · rw [Module19.coordinate_charpoly,hA,dA]
  · rw [Module19.coordinate_charpoly,hB,dB]

end Comparison

/-! prop:full-auto: transfer actual common characteristic polynomials
from the distinguished coefficient embedding to every target embedding.
The construction of the automorphic twist, the common coefficient field,
Chebotarev and Brauer--Nesbitt are NOT proved here. -/
section AllPlaces
variable {E F I L : Type*} [Field E] [Field F]

theorem common_polynomials_all_embeddings (good : Set I)
    (P Q : I → Polynomial E) (f : E →+* F)
    (h : ∀ i ∈ good, (P i).map f = (Q i).map f)
    (K : L → Type*) [∀ l, Field (K l)] (g : ∀ l, E →+* K l) :
    ∀ l i, i ∈ good → (P i).map (g l) = (Q i).map (g l) := by
  intro l i hi
  apply Module15.coefficient_polynomial_transport f (g l)
  exact h i hi

end AllPlaces

end PaperIIClean.Manuscript.Batch9

#print axioms PaperIIClean.Manuscript.Batch9.large_prime_depth
#print axioms PaperIIClean.Manuscript.Batch9.ternary_depth
#print axioms PaperIIClean.Manuscript.Batch9.inverse_cyclotomic_on_geometric
#print axioms PaperIIClean.Manuscript.Batch9.point_count_trace
#print axioms PaperIIClean.Manuscript.Batch9.ternary_branch_and_genus
#print axioms PaperIIClean.Manuscript.Batch9.primitive_image_invariant
#print axioms PaperIIClean.Manuscript.Batch9.primitive_image_fixed
#print axioms PaperIIClean.Manuscript.Batch9.Ordinary
#print axioms PaperIIClean.Manuscript.Batch9.ordinary_from_period_line
#print axioms PaperIIClean.Manuscript.Batch9.both_abelian_parts_zero
#print axioms PaperIIClean.Manuscript.Batch9.two_cusp_branch_large
#print axioms PaperIIClean.Manuscript.Batch9.two_cusp_branch_ternary
#print axioms PaperIIClean.Manuscript.Batch9.both_residual_ratios
#print axioms PaperIIClean.Manuscript.Batch9.parallel_weight_two_unordered
#print axioms PaperIIClean.Manuscript.Batch9.common_frobenius_polynomial
#print axioms PaperIIClean.Manuscript.Batch9.common_polynomials_all_embeddings


/-! Batch E: construct the actual quadratic twist of a matrix action.
Automorphic existence and local-global compatibility remain separate. -/
namespace PaperIIClean.Manuscript.AutomorphicTwist
noncomputable section
variable {E G : Type*} [Field E] [Group G]

def twist (rho : G →* Matrix (Fin 2) (Fin 2) E) (chi : G →* Eˣ) :
    G →* Matrix (Fin 2) (Fin 2) E where
  toFun g := (chi g : E) • rho g
  map_one' := by simp
  map_mul' g h := by
    change (chi (g*h) : E) • rho (g*h) =
      ((chi g : E) • rho g) * ((chi h : E) • rho h)
    rw [map_mul, map_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem twist_trace_det (rho : G →* Matrix (Fin 2) (Fin 2) E)
    (chi : G →* Eˣ) (hchi : ∀ g, (chi g : E)*(chi g : E) = 1) (g : G) :
    Matrix.trace (twist rho chi g) = (chi g : E)*Matrix.trace (rho g) ∧
    (twist rho chi g).det = (rho g).det := by
  exact ⟨Module69.quadratic_twist_trace _ _, Module69.quadratic_twist_det _ _ (hchi g)⟩

theorem twist_twice (rho : G →* Matrix (Fin 2) (Fin 2) E)
    (chi : G →* Eˣ) (hchi : ∀ g, (chi g : E)*(chi g : E) = 1) :
    twist (twist rho chi) chi = rho := by
  ext g i j
  change (chi g : E)*((chi g : E)*rho g i j) = rho g i j
  rw [← mul_assoc,hchi g,one_mul]

theorem twist_restrict_kernel (rho : G →* Matrix (Fin 2) (Fin 2) E)
    (chi : G →* Eˣ) (g : chi.ker) :
    twist rho chi (g : G) = rho g := by
  have hg : chi (g : G) = 1 := g.property
  change (chi (g : G) : E) • rho g = rho g
  rw [hg,Units.val_one,one_smul]

end
end PaperIIClean.Manuscript.AutomorphicTwist
#print axioms PaperIIClean.Manuscript.AutomorphicTwist.twist
#print axioms PaperIIClean.Manuscript.AutomorphicTwist.twist_trace_det
#print axioms PaperIIClean.Manuscript.AutomorphicTwist.twist_twice
#print axioms PaperIIClean.Manuscript.AutomorphicTwist.twist_restrict_kernel


/-! Integrate the previously proved period-line and ordinary quotient
arguments. The geometric period space, its dimensions, and the labelled
Hodge--Tate comparison for finite-image characters remain explicit. -/
namespace PaperIIClean.Manuscript.Batch9
noncomputable section
variable {F E V Y G Q I : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module E V] [AddCommGroup Y] [Module F Y]
  [Module E Y] [IsScalarTower F E Y] [Group G] [Group Q] [Finite Q]

theorem ordinary_from_raynaud_period
    (hd : 0 < Module.finrank F E)
    (hy : Module.finrank F Y = Module.finrank F E)
    (rho : Representation E G V) (rY : Representation E G Y)
    (q : V →ₗ[E] Y) (hq : Function.Surjective q)
    (heq : ∀ g v, q (rho g v) = rY g (q v))
    (pi : G →* Q) (hp : Function.Surjective pi)
    (hk : ∀ g, pi g = 1 → ∀ y, rY g y = y)
    (weights : (G →* Eˣ) → I → ℤ)
    (hfiniteHT : ∀ chi : G →* Eˣ, (Set.range chi).Finite →
      ∀ i, weights chi i = 0) :
    Ordinary rho weights := by
  obtain ⟨hr,chi,hchi,hfin⟩ :=
    PaperIIClean.Manuscript.RaynaudPeriod.period_rank_one_and_character hd hy rY pi hp hk
  obtain ⟨e⟩ := Module58.period_line_equivalence hr
  exact ordinary_from_period_line rho rY q hq heq e chi hchi weights (hfiniteHT chi hfin)

end

/-! One branch polynomial with all verified arithmetic prerequisites
for DDMM(D2), at either cusp. The genus below is a numerical candidate;
identification with the geometric genus and reduction is not asserted. -/
section ToricPrerequisites
open Polynomial NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (s : Bool) (z : K) (x : ℚ)

theorem ddmm_arithmetic_prerequisites
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p) (hx : x ≠ 0)
    (hN : 5 ≤ p^a)
    (hk : 2*(2/((p : ℚ)-1)) ≤ (padicValRat p x : ℚ)-2*(a : ℚ)) :
    (Module42.completedBranchPolynomial p a s z x).Monic ∧
    (Module42.completedBranchPolynomial p a s z x).Splits ∧
    (Module42.completedBranchPolynomial p a s z x).roots.Nodup ∧
    Module42.CompletedClusterBound p a s z x ∧
    ∃ g : ℕ, 2 ≤ g ∧
      (Module42.completedBranchPolynomial p a s z x).natDegree = 2*g+2 := by
  obtain ⟨hm,hd,hs,hn,hc⟩ :=
    Module42.completed_branch_and_cluster_data p a s z x hz ho hx hk
  obtain ⟨g,hg⟩ := (ho.pow : Odd (p^a))
  refine ⟨hm,hs,hn,hc,g,by omega,?_⟩
  omega

end ToricPrerequisites
end PaperIIClean.Manuscript.Batch9
#print axioms PaperIIClean.Manuscript.Batch9.ordinary_from_raynaud_period
#print axioms PaperIIClean.Manuscript.Batch9.ddmm_arithmetic_prerequisites
