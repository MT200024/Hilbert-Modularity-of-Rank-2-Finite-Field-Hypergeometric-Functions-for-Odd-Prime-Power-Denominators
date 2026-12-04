import PaperIIClean.CuspHenselLifting
import PaperIIClean.GPRVGeometricIrreducibility
import PaperIIClean.FullBranchClosureParity
import PaperIIClean.RaynaudTorsionAlgebra
import PaperIIClean.ResidualFrobeniusDensity
import PaperIIClean.OrdinaryPrincipalUnits
import PaperIIClean.PrincipalUnitTopology
import Mathlib

/-!
External mathematical inputs, manuscript of 2026-11-24.
This module supplies independently provable algebraic and arithmetic
components of the cited results. It does not introduce the cited results
as axioms or claim that the geometric and automorphic theorems are
formalized. Consult the manuscript-fidelity register for the boundary
between checked deductions and remaining external results.
-/
namespace PaperIIClean.Manuscript.ExternalInputs
open scoped BigOperators
noncomputable section

section Hensel
variable {R : Type*} [CommRing R] [IsLocalRing R]
local notation "M" => IsLocalRing.maximalIdeal R
local notation "k" => R ⧸ M
local notation "red" => Ideal.Quotient.mk M
local instance : Field k := Ideal.Quotient.field _

/-- input-hensel: all monic integral polynomials, with an arbitrary
simple residue-class root. The nonmonic general case remains separate. -/
theorem monic_hensel [IsAdicComplete M R] (f : Polynomial R)
    (hf : f.Monic) (a : R)
    (ha : (f.map red).eval (red a) = 0)
    (hd : (Polynomial.derivative (f.map red)).eval (red a) ≠ 0) :
    ∃! x : R, f.eval x = 0 ∧ red x = red a := by
  have hm : f.eval a ∈ M :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((Module30.eval_reduce f a).symm.trans ha)
  have hu : IsUnit (red ((Polynomial.derivative f).eval a)) := by
    apply isUnit_iff_ne_zero.mpr
    rw [← Module30.eval_reduce, ← Polynomial.derivative_map]
    exact hd
  obtain ⟨x,hx,hxM⟩ := HenselianRing.is_henselian (R := R) (I := M) f hf a hm hu
  have hxred : red x = red a := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hxM
    rw [map_sub,sub_eq_zero] at h
    exact h
  refine ⟨x,⟨hx,hxred⟩,?_⟩
  intro y hy
  apply Module30.lift_unique f y x hy.1 hx (hy.2.trans hxred.symm)
  rw [hy.2]
  exact hd

theorem monic_hensel_residue [IsAdicComplete M R] (f : Polynomial R)
    (hf : f.Monic) (b : k)
    (hb : (f.map red).eval b = 0)
    (hd : (Polynomial.derivative (f.map red)).eval b ≠ 0) :
    ∃! x : R, f.eval x = 0 ∧ red x = b := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective b
  rw [← ha] at hb hd ⊢
  exact monic_hensel f hf a hb hd
end Hensel

section Newton
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- input-newton: the valuation equation for every root of a binomial.
This is the binomial slope calculation, not the general polygon
root-count theorem. -/
theorem binomial_root_value (w : Valuation K Γ) (n : ℕ)
    (c x : K) (h : ((Polynomial.X : Polynomial K)^n -
      Polynomial.C c).eval x = 0) : (w x)^n = w c := by
  have hx : x^n = c := by
    have hh : x^n-c = 0 := by simpa using h
    exact sub_eq_zero.mp hh
  rw [← map_pow,hx]

theorem binomial_all_root_values (w : Valuation K Γ) (n : ℕ)
    (hn : 0 < n) (c x y : K) (hx : x^n = c) (hy : y^n = c) :
    w x ^ n = w y ^ n := by
  rw [← map_pow,← map_pow,hx,hy]
end Newton

section DDMM
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [DecidableEq K] (w : Valuation K Γ)

/-- input-ddmm: the actual finite family of proper, even, non-ubereven
clusters used by D1. The numerical rank identity with a Jacobian
is a separate geometric theorem. -/
noncomputable def evenNonUberProper (R : Finset K) : Finset (Finset K) := by
  classical
  exact R.powerset.filter (fun S =>
    Module34.IsCluster w R S ∧ S ≠ R ∧ 2 ≤ S.card ∧ S.card % 2 = 0 ∧
    ∃ C ∈ Module41.allChildren w R S, C.card % 2 = 1)

theorem mem_evenNonUberProper (R S : Finset K) :
    S ∈ evenNonUberProper w R ↔
      Module34.IsCluster w R S ∧ S ≠ R ∧ 2 ≤ S.card ∧ S.card % 2 = 0 ∧
      ∃ C : Finset K, Module34.IsChild w R S C ∧ C.card % 2 = 1 := by
  classical
  unfold evenNonUberProper
  rw [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨_,hS,hne,hcard,hev,C,hC,hodd⟩
    exact ⟨hS,hne,hcard,hev,C,(Module41.mem_allChildren w).mp hC,hodd⟩
  · rintro ⟨hS,hne,hcard,hev,C,hC,hodd⟩
    exact ⟨Module34.cluster_subset w hS,hS,hne,hcard,hev,C,
      (Module41.mem_allChildren w).mpr hC,hodd⟩
end DDMM

section Raynaud
variable {T B : Type*} [AddCommGroup T] [AddCommGroup B]

/-- input-raynaud: p-divisibility alone supplies every p-power lift. -/
theorem power_divisible (p : ℕ) (hdiv : ∀ t : T, ∃ s : T, p • s = t)
    (n : ℕ) (y : T) : ∃ t : T, p^n • t = y := by
  induction n generalizing y with
  | zero => exact ⟨y,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := hdiv y
    obtain ⟨t,ht⟩ := ih s
    refine ⟨t,?_⟩
    rw [pow_succ,mul_nsmul,ht,hs]

/-- Exact integral period sequence with no separate p-power root
hypothesis. Analytic uniformization is still an explicit input. -/
theorem integral_period_sequence_of_divisibility
    (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q) (p : ℕ)
    (hfree : ∀ n y, y ∈ Y → p^n • y = 0 → y = 0)
    (hdiv : ∀ t : T, ∃ s : T, p • s = t) :
    Function.Injective (Module88.tateMap q p) ∧
      (∀ y, Module88.periodMap q Y hker hq p y = 0 ↔
        ∃ x, Module88.tateMap q p x = y) ∧
      Function.Surjective (Module88.periodMap q Y hker hq p) :=
  Module88.integral_period_sequence q Y hker hq p hfree hdiv
    (fun n y _ => power_divisible p hdiv n y)
end Raynaud

section HilbertAndCBN
variable {E : Type*} [Field E]

/-- input-hilbert-galois: determinant and trace of a general scalar
twist, not just a quadratic one. -/
theorem scalar_twist_det (A : Matrix (Fin 2) (Fin 2) E) (d : E) :
    (d • A).det = d^2*A.det := by
  simp only [Matrix.det_fin_two,Matrix.smul_apply,smul_eq_mul]
  ring

/-- The actual characteristic polynomial of the twisted rank-two
Frobenius operator, conditional on local-global comparison. -/
theorem scalar_twist_charpoly (A : Matrix (Fin 2) (Fin 2) E) (d : E) :
    (d • A).charpoly = (Polynomial.X : Polynomial E)^2 -
      Polynomial.C (d*Matrix.trace A)*Polynomial.X +
      Polynomial.C (d^2*A.det) := by
  rw [Module19.matrix_charpoly_two]
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.det_fin_two,
    Matrix.smul_apply,smul_eq_mul]
  rw [show d*A 0 0+d*A 1 1 = d*(A 0 0+A 1 1) by ring]
  rw [show d*A 0 0*(d*A 1 1)-d*A 0 1*(d*A 1 0) =
    d^2*(A 0 0*A 1 1-A 0 1*A 1 0) by ring]

/-- input-CBN: in characteristic zero the trace of A and A squared
determine the determinant and hence the rank-two characteristic
polynomial. Brauer--Nesbitt itself is still external. -/
theorem charpoly_of_two_power_traces (A B : Matrix (Fin 2) (Fin 2) E)
    (h2 : (2 : E) ≠ 0) (h : Matrix.trace A = Matrix.trace B)
    (hs : Matrix.trace (A*A) = Matrix.trace (B*B)) :
    A.charpoly = B.charpoly := by
  rw [Module69.matrix_trace_square,Module69.matrix_trace_square,h] at hs
  have hd : A.det = B.det := by
    apply mul_left_cancel₀ h2
    have hh : 2*A.det = 2*B.det := by linear_combination -hs
    exact hh
  rw [Module19.matrix_charpoly_two,Module19.matrix_charpoly_two]
  have htr : A 0 0+A 1 1 = B 0 0+B 1 1 := by
    simpa only [Matrix.trace,Matrix.diag,Fin.sum_univ_two] using h
  have hdet : A 0 0*A 1 1-A 0 1*A 1 0 = B 0 0*B 1 1-B 0 1*B 1 0 := by
    simpa only [Matrix.det_fin_two] using hd
  rw [htr,hdet]
end HilbertAndCBN

section CFT
variable {G H U : Type*} [Group G] [Group H] [CommGroup U]

/-- input-cft: a surjective reciprocity homomorphism preserves the
entire image of a character under pullback. The arithmetic
reciprocity map is not constructed here. -/
theorem character_range_pullback (f : H →* G) (hf : Function.Surjective f)
    (chi : G →* U) : Set.range (chi.comp f) = Set.range chi := by
  ext u
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨f h,rfl⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨h,hh⟩ := hf g
    exact ⟨h,by change chi (f h) = chi g; rw [hh]⟩

theorem finite_character_pullback (f : H →* G) (hf : Function.Surjective f)
    (chi : G →* U) : (Set.range (chi.comp f)).Finite ↔ (Set.range chi).Finite := by
  rw [character_range_pullback f hf chi]
end CFT

section IndexTwo
variable {E : Type*} [Field E]

/-- input-index-two: in the split induced model, conjugation by
diag(1,-1) fixes the diagonal kernel action and negates the
off-diagonal action. This proves the self-twist calculation for
the induced case once the two-line model has been constructed. -/
theorem diagonal_sign_conjugation (a b : E) (x : E × E) :
    (a*x.1,-(b*x.2)) = (a*x.1,b*(-x.2)) := by
  congr 1
  ring

theorem antidiagonal_sign_conjugation (a b : E) (x : E × E) :
    (-(a*x.2),b*x.1) = (a*(-x.2),b*x.1) := by
  congr 1
  ring

theorem induced_self_twist (A : (E × E) →ₗ[E] (E × E))
    (d : E) (h : (d = 1 ∧ ∃ a b : E, ∀ x, A x = (a*x.1,b*x.2)) ∨
      (d = -1 ∧ ∃ a b : E, ∀ x, A x = (a*x.2,b*x.1))) :
    ∀ x : E × E, A (x.1,-x.2) = d • ((A x).1,-(A x).2) := by
  intro x
  rcases h with ⟨rfl,a,b,hA⟩ | ⟨rfl,a,b,hA⟩
  · rw [hA (x.1,-x.2),hA x,one_smul]
    apply Prod.ext <;> dsimp <;> ring
  · rw [hA (x.1,-x.2),hA x,neg_one_smul]
    apply Prod.ext <;> dsimp <;> ring
end IndexTwo

section RankOne
variable {G U : Type*} [Group G] [CommGroup U]

/-- input-rankone-global: uniqueness of the finite factor at a fixed
cyclotomic exponent.
The global algebraicity theorem is not asserted. -/
theorem finite_factor_unique_at_fixed_power (chi nu mu eps : G →* U)
    (n : ℤ) (hnu : ∀ g, chi g = nu g*(eps g)^n)
    (hmu : ∀ g, chi g = mu g*(eps g)^n) : nu = mu := by
  apply MonoidHom.ext
  intro g
  exact mul_right_cancel ((hnu g).symm.trans (hmu g))

/-- input-rankone-derham: removal of a finite reciprocity factor
does not affect the finite-image conclusion. The local de Rham
classification remains the source of the algebraic expression. -/
theorem finite_product_characters (chi nu : G →* U)
    (hchi : (Set.range chi).Finite) (hnu : (Set.range nu).Finite) :
    (Set.range (fun g => chi g*nu g)).Finite := by
  apply ((hchi.prod hnu).image (fun z : U × U => z.1*z.2)).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨(chi g,nu g),⟨⟨g,rfl⟩,⟨g,rfl⟩⟩,rfl⟩

/-- SWquoted: the prescribed local character factors are actually
recovered from the two ordinary characters and their chosen lifts.
The lifting theorem is not a conclusion of this algebra. -/
theorem ordinary_diagonal_factorization (psi1 psi2 lift1 lift2 : G →* U) :
    ∃ phi1 phi2 : G →* U,
      (∀ g, phi1 g*lift1 g = psi1 g) ∧
      (∀ g, phi2 g*lift2 g = psi2 g) :=
  ⟨Module14.removeCharacter psi1 lift1,Module14.removeCharacter psi2 lift2,
    Module14.removal_recovers psi1 lift1,Module14.removal_recovers psi2 lift2⟩
end RankOne

end
end PaperIIClean.Manuscript.ExternalInputs

#print axioms PaperIIClean.Manuscript.ExternalInputs.monic_hensel_residue
#print axioms PaperIIClean.Manuscript.ExternalInputs.binomial_root_value
#print axioms PaperIIClean.Manuscript.ExternalInputs.mem_evenNonUberProper
#print axioms PaperIIClean.Manuscript.ExternalInputs.integral_period_sequence_of_divisibility
#print axioms PaperIIClean.Manuscript.ExternalInputs.scalar_twist_charpoly
#print axioms PaperIIClean.Manuscript.ExternalInputs.charpoly_of_two_power_traces
#print axioms PaperIIClean.Manuscript.ExternalInputs.character_range_pullback
#print axioms PaperIIClean.Manuscript.ExternalInputs.induced_self_twist
#print axioms PaperIIClean.Manuscript.ExternalInputs.finite_factor_unique_at_fixed_power
#print axioms PaperIIClean.Manuscript.ExternalInputs.finite_product_characters
#print axioms PaperIIClean.Manuscript.ExternalInputs.ordinary_diagonal_factorization

namespace PaperIIClean.Manuscript.ExternalInputs

section GPRV
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- G2 good-prime condition: for an actual multiplicative valuation,
the product is a unit exactly when both factors are units.
The sheaf and Frobenius trace comparison of GPRV are not asserted. -/
theorem gprv_good_specialization (w : Valuation K Γ) (x : K) :
    w (x*(x-1)) = 1 ↔ w x = 1 ∧ w (x-1) = 1 := by
  constructor
  · intro h
    rw [map_mul] at h
    have hx : w x ≤ 1 := by
      by_contra hn
      have hx' : 1 < w x := lt_of_not_ge hn
      have hy : 1 < w (x-1) := by
        by_contra hny
        have hy' : w (x-1) ≤ 1 := le_of_not_gt hny
        have hz := w.map_sub_le hy' (show w (-1 : K) ≤ 1 by simp)
        rw [show x-1-(-1) = x by ring] at hz
        exact hn hz
      have hp : w x ≤ w x*w (x-1) := by
        calc
          w x = w x*1 := by rw [mul_one]
          _ ≤ w x*w (x-1) := mul_le_mul_of_nonneg_left hy.le (show 0 ≤ w x from zero_le)
      rw [h] at hp
      exact hn hp
    have hy : w (x-1) ≤ 1 := w.map_sub_le hx (by simp)
    have hx1 : 1 ≤ w x := by
      calc
        1 = w x*w (x-1) := h.symm
        _ ≤ w x*1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ w x from zero_le)
        _ = w x := mul_one _
    have hxeq : w x = 1 := le_antisymm hx hx1
    rw [hxeq,one_mul] at h
    exact ⟨hxeq,h⟩
  · rintro ⟨hx,hy⟩
    rw [map_mul,hx,hy,one_mul]
end GPRV

/-- input-poincare-toric: for a finite family of factors with additive
dimensions and toric ranks, total toricity forces every factor to
have zero abelian rank. The existence of the isogeny factorization
and the geometric additivity are not asserted. -/
theorem all_factors_totally_toric {I : Type*} (S : Finset I)
    (d t a : I → ℕ)
    (h : ∀ i ∈ S, d i = t i+a i)
    (hT : (∑ i ∈ S, t i) = ∑ i ∈ S, d i) :
    ∀ i ∈ S, t i = d i ∧ a i = 0 := by
  classical
  have hsum : (∑ i ∈ S, d i) = ∑ i ∈ S, (t i+a i) :=
    Finset.sum_congr rfl h
  rw [Finset.sum_add_distrib, ← hT] at hsum
  have hz : (∑ i ∈ S, a i) = 0 := by omega
  intro i hi
  have ha : a i = 0 := by
    have hle : a i ≤ ∑ j ∈ S, a j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) hi
    omega
  exact ⟨by rw [h i hi,ha,add_zero],ha⟩

end PaperIIClean.Manuscript.ExternalInputs
#print axioms PaperIIClean.Manuscript.ExternalInputs.gprv_good_specialization
#print axioms PaperIIClean.Manuscript.ExternalInputs.all_factors_totally_toric
