
import Mathlib.Tactic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite

/-!
Paper II, authoritative manuscript uploaded 2026-11-24.
Labels: lem:toric-factor, cor:B-toric, eq:Raynaud, lem:Y-rankone.

The toric rank argument and the finite-level group algebra of Raynaud
uniformization. The torus is written additively (nsmul stands for taking
an nth power). The quotient map, its kernel, divisibility and lattice
torsion-freeness are explicit hypotheses. No geometric uniformization,
Tate module construction, or p-adic Hodge theory is asserted here.
-/

namespace PaperIIClean.Module12

section Ranks

/-- Equality in the sum of two toric rank bounds forces equality in both. -/
theorem toric_rank_factors (dJ dB dC tJ tB tC : ℕ)
    (hD : dJ = dB+dC) (hT : tJ = tB+tC) (hJ : tJ = dJ)
    (hB : tB ≤ dB) (hC : tC ≤ dC) : tB = dB ∧ tC = dC := by
  constructor
  · omega
  · omega

/-- The dimension identity for a nonzero field degree forces rank one. -/
theorem period_rank_one (d r : ℕ) (hd : 0 < d) (h : d*r = d) : r = 1 := by
  apply mul_left_cancel₀ (Nat.ne_of_gt hd)
  simpa only [mul_one] using h

end Ranks

section Torsion

variable {T B : Type*} [AddCommGroup T] [AddCommGroup B]

/-- An n-torsion point has a period for every choice of lift. -/
theorem lift_period (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (n : ℕ) (t : T) (b : B)
    (ht : q t = b) (hb : n • b = 0) : n • t ∈ Y := by
  apply (hker (n • t)).1
  rw [map_nsmul, ht, hb]

/-- Every torsion point has a lift whose n-fold multiple is in the lattice. -/
theorem torsion_period_exists (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q)
    (n : ℕ) (b : B) (hb : n • b = 0) :
    ∃ t : T, q t = b ∧ n • t ∈ Y := by
  obtain ⟨t, ht⟩ := hq b
  exact ⟨t, ht, lift_period q Y hker n t b ht hb⟩

/-- Two lifts of the same point differ by a lattice element. -/
theorem lifts_differ_in_lattice (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (t s : T) (ht : q t = q s) :
    t-s ∈ Y := by
  apply (hker (t-s)).1
  rw [map_sub, ht, sub_self]

/-- Independence of the period class modulo nY, stated as an explicit witness. -/
theorem boundary_independent (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (n : ℕ) (t s : T)
    (ht : q t = q s) : ∃ y : T, y ∈ Y ∧ n • y = n • t - n • s := by
  refine ⟨t-s, lifts_differ_in_lattice q Y hker t s ht, ?_⟩
  rw [nsmul_sub]

/-- The period of a sum of lifts is the sum of their periods. -/
theorem boundary_additive (q : T →+ B) (n : ℕ) (t s : T) :
    q (t+s) = q t+q s ∧ n • (t+s) = n • t+n • s := by
  constructor
  · rw [map_add]
  · rw [nsmul_add]

/-- Every lattice element is a period of a torsion point if nth roots exist. -/
theorem boundary_surjective (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (n : ℕ)
    (hdiv : ∀ y : T, y ∈ Y → ∃ t : T, n • t = y)
    (y : T) (hy : y ∈ Y) :
    ∃ t : T, n • t = y ∧ n • q t = 0 := by
  obtain ⟨t, ht⟩ := hdiv y hy
  refine ⟨t, ht, ?_⟩
  rw [← map_nsmul, ht]
  exact (hker y).2 hy

/-- A period is zero modulo nY iff the point has an n-torsion lift. -/
theorem boundary_zero_iff_torsion_lift (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (n : ℕ) (t : T) (b : B)
    (ht : q t = b) :
    (∃ y : T, y ∈ Y ∧ n • y = n • t) ↔
      (∃ s : T, q s = b ∧ n • s = 0) := by
  constructor
  · rintro ⟨y, hy, hny⟩
    refine ⟨t-y, ?_, ?_⟩
    · rw [map_sub, ht, (hker y).2 hy, sub_zero]
    · rw [nsmul_sub, hny, sub_self]
  · rintro ⟨s, hs, hns⟩
    refine ⟨t-s, lifts_differ_in_lattice q Y hker t s (ht.trans hs.symm), ?_⟩
    rw [nsmul_sub, hns, sub_zero]

/-- The restriction of the quotient map to n-torsion has trivial kernel
if the lattice has no n-torsion. -/
theorem torsion_kernel_zero (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (n : ℕ)
    (hfree : ∀ y : T, y ∈ Y → n • y = 0 → y = 0)
    (t : T) (ht : q t = 0) (hn : n • t = 0) : t = 0 := by
  exact hfree t ((hker t).1 ht) hn

/-- The same hypothesis gives injectivity on the n-torsion subgroup. -/
theorem torsion_lift_unique (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (n : ℕ)
    (hfree : ∀ y : T, y ∈ Y → n • y = 0 → y = 0)
    (t s : T) (ht : q t = q s) (hn : n • t = 0) (hs : n • s = 0) :
    t = s := by
  apply sub_eq_zero.mp
  apply hfree (t-s) (lifts_differ_in_lattice q Y hker t s ht)
  rw [nsmul_sub, hn, hs, sub_zero]

/-- Compatibility of a higher-level period with multiplication by p. -/
theorem period_transition (q : T →+ B) (n p : ℕ) (t : T) :
    q (p • t) = p • q t ∧ n • (p • t) = (n*p) • t := by
  constructor
  · rw [map_nsmul]
  · rw [Nat.mul_comm n p, mul_nsmul]

end Torsion

section Transition

variable {T : Type*} [AddCommGroup T]

/-- Divisibility of the covering group gives surjectivity of the transition
from (n*p)-torsion to n-torsion. -/
theorem torsion_transition_surjective (n p : ℕ)
    (hdiv : ∀ t : T, ∃ s : T, p • s = t)
    (t : T) (ht : n • t = 0) :
    ∃ s : T, p • s = t ∧ (n*p) • s = 0 := by
  obtain ⟨s, hs⟩ := hdiv t
  refine ⟨s, hs, ?_⟩
  rw [Nat.mul_comm n p, mul_nsmul, hs, ht]

end Transition

end PaperIIClean.Module12

#print axioms PaperIIClean.Module12.toric_rank_factors
#print axioms PaperIIClean.Module12.period_rank_one
#print axioms PaperIIClean.Module12.lift_period
#print axioms PaperIIClean.Module12.torsion_period_exists
#print axioms PaperIIClean.Module12.lifts_differ_in_lattice
#print axioms PaperIIClean.Module12.boundary_independent
#print axioms PaperIIClean.Module12.boundary_additive
#print axioms PaperIIClean.Module12.boundary_surjective
#print axioms PaperIIClean.Module12.boundary_zero_iff_torsion_lift
#print axioms PaperIIClean.Module12.torsion_kernel_zero
#print axioms PaperIIClean.Module12.torsion_lift_unique
#print axioms PaperIIClean.Module12.period_transition
#print axioms PaperIIClean.Module12.torsion_transition_surjective

/-! Module 56: actual finite-level homomorphisms in the Raynaud
sequence. The geometric quotient, divisibility and torsion-free
period lattice remain inputs from manuscript eq:Raynaud. -/
namespace PaperIIClean.Module56
open scoped Classical

variable {T B : Type*} [AddCommGroup T] [AddCommGroup B]

def torsion (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {x | n • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change n • a = 0 at ha
    change n • b = 0 at hb
    change n • (a+b) = 0
    rw [nsmul_add,ha,hb,add_zero]
  neg_mem' := by
    intro a ha
    change n • a = 0 at ha
    change n • (-a) = 0
    rw [smul_neg,ha,neg_zero]

def multiples (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {x | ∃ y : A, n • y = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y, by rw [nsmul_add,hx,hy]⟩
  neg_mem' := by
    rintro a ⟨x,hx⟩
    exact ⟨-x, by rw [smul_neg,hx]⟩

def torsionMap (q : T →+ B) (n : ℕ) : torsion T n →+ torsion B n where
  toFun t := ⟨q t, by
    change n • q (t : T) = 0
    rw [← map_nsmul,show n • (t : T) = 0 from t.property,map_zero]⟩
  map_zero' := by apply Subtype.ext; exact map_zero q
  map_add' a b := by apply Subtype.ext; exact map_add q (a : T) (b : T)

theorem torsionMap_injective (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (n : ℕ)
    (hfree : ∀ y : T, y ∈ Y → n • y = 0 → y = 0) :
    Function.Injective (torsionMap q n) := by
  intro t s h
  apply Subtype.ext
  exact Module12.torsion_lift_unique q Y hker n hfree t s
    (congrArg (fun b : torsion B n => (b : B)) h) t.property s.property

/-- A period of a chosen lift, as an element of the period lattice. -/
def period (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (n : ℕ)
    (t : T) (ht : n • q t = 0) : Y :=
  ⟨n • t, Module12.lift_period q Y hker n t (q t) rfl ht⟩

theorem period_class_independent (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (n : ℕ)
    (t s : T) (ht : n • q t = 0) (hs : n • q s = 0) (he : q t = q s) :
    (period q Y hker n t ht : Y ⧸ multiples Y n) =
      (period q Y hker n s hs : Y ⧸ multiples Y n) := by
  apply QuotientAddGroup.eq.mpr
  refine ⟨⟨s-t, Module12.lifts_differ_in_lattice q Y hker s t he.symm⟩, ?_⟩
  apply Subtype.ext
  change n • (s-t) = -(n • t) + n • s
  rw [nsmul_sub]
  abel

noncomputable def boundary (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q)
    (n : ℕ) (b : torsion B n) : Y ⧸ multiples Y n :=
  period q Y hker n (Classical.choose (hq b))
    (by rw [Classical.choose_spec (hq b)]; exact b.property)

theorem boundary_lift (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q)
    (n : ℕ) (b : torsion B n) (t : T) (ht : q t = b) :
    boundary q Y hker hq n b =
      (period q Y hker n t (by rw [ht]; exact b.property) : Y ⧸ multiples Y n) := by
  unfold boundary
  apply period_class_independent
  exact (Classical.choose_spec (hq b)).trans ht.symm

/-- The actual homomorphism to Y/nY, not just a witness of well-definedness. -/
noncomputable def boundaryHom (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q)
    (n : ℕ) : torsion B n →+ Y ⧸ multiples Y n where
  toFun := boundary q Y hker hq n
  map_zero' := by
    rw [boundary_lift q Y hker hq n 0 0 (map_zero q)]
    have h : period q Y hker n 0 (by simp) = 0 := by
      apply Subtype.ext
      simp [period]
    rw [h]
    rfl
  map_add' a b := by
    obtain ⟨t,ht⟩ := hq (a : B)
    obtain ⟨s,hs⟩ := hq (b : B)
    have hab : q (t+s) = (↑(a+b) : B) := by
      rw [map_add,ht,hs]
      rfl
    rw [boundary_lift q Y hker hq n (a+b) (t+s) hab,
      boundary_lift q Y hker hq n a t ht,
      boundary_lift q Y hker hq n b s hs]
    have h : period q Y hker n (t+s) (by rw [hab]; exact (a+b).property) =
        period q Y hker n t (by rw [ht]; exact a.property) +
        period q Y hker n s (by rw [hs]; exact b.property) := by
      apply Subtype.ext
      exact nsmul_add t s n
    rw [h]
    rfl

theorem boundaryHom_surjective (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q)
    (n : ℕ) (hdiv : ∀ y : T, y ∈ Y → ∃ t : T, n • t = y) :
    Function.Surjective (boundaryHom q Y hker hq n) := by
  intro c
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (multiples Y n) c
  obtain ⟨t,ht,hb⟩ := Module12.boundary_surjective q Y hker n hdiv y y.property
  refine ⟨⟨q t,hb⟩,?_⟩
  change boundary q Y hker hq n ⟨q t,hb⟩ = _
  rw [boundary_lift q Y hker hq n ⟨q t,hb⟩ t rfl]
  have h : period q Y hker n t hb = y := Subtype.ext ht
  rw [h]
  rfl

theorem boundaryHom_exact (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q)
    (n : ℕ) (b : torsion B n) :
    boundaryHom q Y hker hq n b = 0 ↔ ∃ t : torsion T n, torsionMap q n t = b := by
  obtain ⟨s,hs⟩ := hq (b : B)
  change boundary q Y hker hq n b = 0 ↔ _
  rw [boundary_lift q Y hker hq n b s hs, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨y,hy⟩
    have hy' : n • (y : T) = n • s := congrArg Subtype.val hy
    obtain ⟨t,ht,hn⟩ := (Module12.boundary_zero_iff_torsion_lift q Y hker n s b hs).mp
      ⟨y,y.property,hy'⟩
    exact ⟨⟨t,hn⟩,Subtype.ext ht⟩
  · rintro ⟨t,ht⟩
    obtain ⟨y,hy,hny⟩ := (Module12.boundary_zero_iff_torsion_lift q Y hker n s b hs).mpr
      ⟨t,congrArg Subtype.val ht,t.property⟩
    exact ⟨⟨y,hy⟩,Subtype.ext hny⟩

end PaperIIClean.Module56
#print axioms PaperIIClean.Module56.torsionMap_injective
#print axioms PaperIIClean.Module56.boundaryHom
#print axioms PaperIIClean.Module56.boundaryHom_surjective
#print axioms PaperIIClean.Module56.boundaryHom_exact

/-! Module 87: actual countable inverse-limit groups and exactness.
This proves the inverse-limit step of Raynaud's Tate sequence once
the finite-level geometric exact sequences and commuting transition
maps are supplied. No analytic uniformization is asserted. -/
namespace PaperIIClean.Module87

variable {A B C : ℕ → Type*}
variable [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, AddCommGroup (C n)]

def compatible (t : ∀ n, A (n+1) →+ A n) : AddSubgroup (∀ n, A n) where
  carrier := {x | ∀ n, t n (x (n+1)) = x n}
  zero_mem' := by intro n; exact map_zero (t n)
  add_mem' := by
    intro x y hx hy n
    change t n (x (n+1)+y (n+1)) = x n + y n
    rw [map_add,hx n,hy n]
  neg_mem' := by
    intro x hx n
    change t n (-(x (n+1))) = -(x n)
    rw [map_neg,hx n]

def limitMap (a : ∀ n, A (n+1) →+ A n) (b : ∀ n, B (n+1) →+ B n)
    (f : ∀ n, A n →+ B n)
    (hf : ∀ n x, b n (f (n+1) x) = f n (a n x)) :
    compatible a →+ compatible b where
  toFun x := ⟨fun n => f n (x.val n), by
    intro n
    change b n (f (n+1) (x.val (n+1))) = f n (x.val n)
    rw [hf,x.property n]⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero (f n)
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add (f n) (x.val n) (y.val n)

theorem limitMap_injective
    (a : ∀ n, A (n+1) →+ A n) (b : ∀ n, B (n+1) →+ B n)
    (f : ∀ n, A n →+ B n)
    (hf : ∀ n x, b n (f (n+1) x) = f n (a n x))
    (hi : ∀ n, Function.Injective (f n)) :
    Function.Injective (limitMap a b f hf) := by
  intro x y h
  apply Subtype.ext
  funext n
  apply hi n
  exact congrArg (fun z : compatible b => z.val n) h

/-- Exactness at the middle inverse limit follows from uniqueness
of the pointwise lifts along the injective left maps. -/
theorem limitMap_exact
    (a : ∀ n, A (n+1) →+ A n) (b : ∀ n, B (n+1) →+ B n)
    (c : ∀ n, C (n+1) →+ C n)
    (f : ∀ n, A n →+ B n) (q : ∀ n, B n →+ C n)
    (hf : ∀ n x, b n (f (n+1) x) = f n (a n x))
    (hq : ∀ n x, c n (q (n+1) x) = q n (b n x))
    (hi : ∀ n, Function.Injective (f n))
    (he : ∀ n y, q n y = 0 ↔ ∃ x, f n x = y)
    (y : compatible b) :
    limitMap b c q hq y = 0 ↔ ∃ x, limitMap a b f hf x = y := by
  classical
  constructor
  · intro hy
    have hz (n : ℕ) : q n (y.val n) = 0 :=
      congrArg (fun z : compatible c => z.val n) hy
    let x : ∀ n, A n := fun n => Classical.choose ((he n _).mp (hz n))
    have hx (n : ℕ) : f n (x n) = y.val n :=
      Classical.choose_spec ((he n _).mp (hz n))
    have hc : x ∈ compatible a := by
      intro n
      apply hi n
      rw [← hf,hx,hx,y.property n]
    refine ⟨⟨x,hc⟩,?_⟩
    apply Subtype.ext
    funext n
    exact hx n
  · rintro ⟨x,rfl⟩
    apply Subtype.ext
    funext n
    exact (he n _).mpr ⟨x.val n,rfl⟩

/-- Lift a prescribed compatible pair one level further, using the
surjectivity of the transition maps of the kernel system. -/
theorem lift_next
    (a : ∀ n, A (n+1) →+ A n) (b : ∀ n, B (n+1) →+ B n)
    (c : ∀ n, C (n+1) →+ C n)
    (f : ∀ n, A n →+ B n) (q : ∀ n, B n →+ C n)
    (hf : ∀ n x, b n (f (n+1) x) = f n (a n x))
    (hq : ∀ n x, c n (q (n+1) x) = q n (b n x))
    (he : ∀ n y, q n y = 0 ↔ ∃ x, f n x = y)
    (ha : ∀ n, Function.Surjective (a n)) (hs : ∀ n, Function.Surjective (q n))
    (z : compatible c) (n : ℕ) (y : B n) (hy : q n y = z.val n) :
    ∃ u : B (n+1), q (n+1) u = z.val (n+1) ∧ b n u = y := by
  obtain ⟨v,hv⟩ := hs (n+1) (z.val (n+1))
  have hd : q n (y-b n v) = 0 := by
    rw [map_sub,hy,← hq,hv,z.property n,sub_self]
  obtain ⟨w,hw⟩ := (he n _).mp hd
  obtain ⟨w',hw'⟩ := ha n w
  have hfzero : q (n+1) (f (n+1) w') = 0 :=
    (he (n+1) _).mpr ⟨w',rfl⟩
  refine ⟨v+f (n+1) w',?_,?_⟩
  · rw [map_add,hv,hfzero,add_zero]
  · rw [map_add,hf,hw',hw]
    abel

/-- The countable inverse limit of these short exact sequences
is right exact when the kernel transitions are surjective. -/
theorem limitMap_surjective
    (a : ∀ n, A (n+1) →+ A n) (b : ∀ n, B (n+1) →+ B n)
    (c : ∀ n, C (n+1) →+ C n)
    (f : ∀ n, A n →+ B n) (q : ∀ n, B n →+ C n)
    (hf : ∀ n x, b n (f (n+1) x) = f n (a n x))
    (hq : ∀ n x, c n (q (n+1) x) = q n (b n x))
    (he : ∀ n y, q n y = 0 ↔ ∃ x, f n x = y)
    (ha : ∀ n, Function.Surjective (a n)) (hs : ∀ n, Function.Surjective (q n)) :
    Function.Surjective (limitMap b c q hq) := by
  classical
  intro z
  let step (n : ℕ) (y : {u : B n // q n u = z.val n}) :
      {u : B (n+1) // q (n+1) u = z.val (n+1)} :=
    ⟨Classical.choose (lift_next a b c f q hf hq he ha hs z n y.val y.property),
      (Classical.choose_spec (lift_next a b c f q hf hq he ha hs z n y.val y.property)).1⟩
  let y : ∀ n, {u : B n // q n u = z.val n} :=
    Nat.rec (⟨Classical.choose (hs 0 (z.val 0)), Classical.choose_spec (hs 0 (z.val 0))⟩)
      (fun n u => step n u)
  have hy (n : ℕ) : b n (y (n+1)).val = (y n).val := by
    change b n (step n (y n)).val = (y n).val
    exact (Classical.choose_spec (lift_next a b c f q hf hq he ha hs z n
      (y n).val (y n).property)).2
  refine ⟨⟨fun n => (y n).val,hy⟩,?_⟩
  apply Subtype.ext
  funext n
  exact (y n).property

end PaperIIClean.Module87
#print axioms PaperIIClean.Module87.limitMap_injective
#print axioms PaperIIClean.Module87.limitMap_exact
#print axioms PaperIIClean.Module87.limitMap_surjective

/-! Module 88: transition homomorphisms on the actual torsion
subgroups and period quotients, and the integral inverse-limit
exact sequence for the additive uniformization model.
The geometric analytic uniformization remains an explicit input. -/
namespace PaperIIClean.Module88

variable {T B : Type*} [AddCommGroup T] [AddCommGroup B]

def torsionTransition (A : Type*) [AddCommGroup A] (p n : ℕ) :
    Module56.torsion A (p^(n+1)) →+ Module56.torsion A (p^n) where
  toFun x := ⟨p • (x : A), by
    let y : A := x.val
    change (p^n) • (p • y) = 0
    have hx : p^(n+1) • y = 0 := x.property
    rw [pow_succ,Nat.mul_comm (p^n) p,mul_nsmul] at hx
    exact hx⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; exact nsmul_add (x : A) (y : A) p

theorem torsionTransition_surjective (A : Type*) [AddCommGroup A] (p n : ℕ)
    (hdiv : ∀ t : A, ∃ s : A, p • s = t) :
    Function.Surjective (torsionTransition A p n) := by
  intro x
  obtain ⟨s,hs,ht⟩ := Module12.torsion_transition_surjective (p^n) p hdiv
    (x : A) x.property
  refine ⟨⟨s,?_⟩,?_⟩
  · change p^(n+1) • s = 0
    rw [pow_succ]
    exact ht
  · exact Subtype.ext hs

theorem torsionMap_transition (q : T →+ B) (p n : ℕ)
    (x : Module56.torsion T (p^(n+1))) :
    torsionTransition B p n (Module56.torsionMap q (p^(n+1)) x) =
      Module56.torsionMap q (p^n) (torsionTransition T p n x) := by
  apply Subtype.ext
  change p • q (x : T) = q (p • (x : T))
  rw [map_nsmul]

def periodTransition (Y : AddSubgroup T) (p n : ℕ) :
    (Y ⧸ Module56.multiples Y (p^(n+1))) →+
      (Y ⧸ Module56.multiples Y (p^n)) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id Y) (by
    rintro y ⟨z,hz⟩
    change ∃ w : Y, p^n • w = y
    refine ⟨p • z,?_⟩
    rw [pow_succ,Nat.mul_comm (p^n) p,mul_nsmul] at hz
    exact hz)

theorem periodTransition_mk (Y : AddSubgroup T) (p n : ℕ) (y : Y) :
    periodTransition Y p n (y : Y ⧸ Module56.multiples Y (p^(n+1))) =
      (y : Y ⧸ Module56.multiples Y (p^n)) := rfl

/-- The boundary maps commute with multiplication by p on torsion
and natural reduction on the period quotients. -/
theorem boundary_transition (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q)
    (p n : ℕ) (x : Module56.torsion B (p^(n+1))) :
    periodTransition Y p n (Module56.boundaryHom q Y hker hq (p^(n+1)) x) =
      Module56.boundaryHom q Y hker hq (p^n) (torsionTransition B p n x) := by
  obtain ⟨t,ht⟩ := hq (x : B)
  have ht' : q (p • t) = (torsionTransition B p n x : B) := by
    change q (p • t) = p • (x : B)
    rw [map_nsmul,ht]
  change periodTransition Y p n (Module56.boundary q Y hker hq (p^(n+1)) x) =
    Module56.boundary q Y hker hq (p^n) (torsionTransition B p n x)
  rw [Module56.boundary_lift q Y hker hq (p^(n+1)) x t ht,
    periodTransition_mk,Module56.boundary_lift q Y hker hq (p^n)
      (torsionTransition B p n x) (p • t) ht']
  congr 1
  apply Subtype.ext
  change p^(n+1) • t = p^n • (p • t)
  rw [pow_succ,Nat.mul_comm (p^n) p,mul_nsmul]

abbrev TateGroup (A : Type*) [AddCommGroup A] (p : ℕ) : Type _ :=
  ↥(Module87.compatible (A := fun n => ↥(Module56.torsion A (p^n))) (torsionTransition A p))

abbrev PeriodCompletion (Y : AddSubgroup T) (p : ℕ) : Type _ :=
  ↥(Module87.compatible (A := fun n => Y ⧸ Module56.multiples Y (p^n)) (periodTransition Y p))

def tateMap (q : T →+ B) (p : ℕ) : TateGroup T p →+ TateGroup B p :=
  Module87.limitMap (A := fun n => ↥(Module56.torsion T (p^n)))
    (B := fun n => ↥(Module56.torsion B (p^n)))
    (torsionTransition T p) (torsionTransition B p)
    (fun n => Module56.torsionMap q (p^n)) (torsionMap_transition q p)

noncomputable def periodMap (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q) (p : ℕ) :
    TateGroup B p →+ PeriodCompletion Y p :=
  Module87.limitMap (A := fun n => ↥(Module56.torsion B (p^n)))
    (B := fun n => Y ⧸ Module56.multiples Y (p^n))
    (torsionTransition B p) (periodTransition Y p)
    (fun n => Module56.boundaryHom q Y hker hq (p^n))
    (boundary_transition q Y hker hq p)

/-- The inverse-limit sequence is short exact under the precise
additive uniformization, divisibility and torsion-free hypotheses. -/
theorem integral_period_sequence (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q) (p : ℕ)
    (hfree : ∀ n y, y ∈ Y → p^n • y = 0 → y = 0)
    (hdiv : ∀ t : T, ∃ s : T, p • s = t)
    (hroot : ∀ n (y : T), y ∈ Y → ∃ t : T, p^n • t = y) :
    Function.Injective (tateMap q p) ∧
      (∀ y, periodMap q Y hker hq p y = 0 ↔ ∃ x, tateMap q p x = y) ∧
      Function.Surjective (periodMap q Y hker hq p) := by
  have hi (n : ℕ) : Function.Injective (Module56.torsionMap q (p^n)) :=
    Module56.torsionMap_injective q Y hker (p^n) (hfree n)
  have he (n : ℕ) (y : Module56.torsion B (p^n)) :
      Module56.boundaryHom q Y hker hq (p^n) y = 0 ↔
        ∃ x, Module56.torsionMap q (p^n) x = y :=
    Module56.boundaryHom_exact q Y hker hq (p^n) y
  let A := fun n : ℕ => ↥(Module56.torsion T (p^n))
  let C := fun n : ℕ => Y ⧸ Module56.multiples Y (p^n)
  let B' := fun n : ℕ => ↥(Module56.torsion B (p^n))
  refine ⟨Module87.limitMap_injective (A := A) (B := B') _ _ _ _ hi,?_,?_⟩
  · intro y
    exact Module87.limitMap_exact (A := A) (B := B') (C := C) _ _ _ _ _ _ _ hi he y
  · exact Module87.limitMap_surjective (A := A) (B := B') (C := C)
      (torsionTransition T p) (torsionTransition B p) (periodTransition Y p)
      (fun n => Module56.torsionMap q (p^n))
      (fun n => Module56.boundaryHom q Y hker hq (p^n))
      (torsionMap_transition q p) (boundary_transition q Y hker hq p) he
      (fun n => torsionTransition_surjective T p n hdiv)
      (fun n => Module56.boundaryHom_surjective q Y hker hq (p^n) (hroot n))

end PaperIIClean.Module88
#print axioms PaperIIClean.Module88.torsionTransition_surjective
#print axioms PaperIIClean.Module88.boundary_transition
#print axioms PaperIIClean.Module88.integral_period_sequence

/-! Manuscript lem:toric-factor. Use the dimension and toric rank
identities of the semistable factors after a common extension to
deduce vanishing of the abelian part in both factors. The external
Poincare reducibility, semistable reduction and splitting results
are not asserted by the rank calculation. -/
namespace PaperIIClean.Manuscript.ToricFactor

theorem abelian_parts_vanish
    (dJ dB dC tJ tB tC aB aC : ℕ)
    (hD : dJ = dB+dC) (hT : tJ = tB+tC) (hJ : tJ = dJ)
    (hB : dB = tB+aB) (hC : dC = tC+aC) :
    tB = dB ∧ tC = dC ∧ aB = 0 ∧ aC = 0 := by
  obtain ⟨hb,hc⟩ := Module12.toric_rank_factors dJ dB dC tJ tB tC hD hT hJ
    (by omega) (by omega)
  exact ⟨hb,hc,by omega,by omega⟩

/-- The deduction works for an arbitrary dimension/toric-rank model
with additive product dimensions and toric rank invariant under
the supplied isogeny. It does not construct geometric reduction. -/
theorem subquotient_totally_toric {A : Type*}
    (dim toric abelian : A → ℕ) (J B C : A)
    (hJ : toric J = dim J)
    (hD : dim J = dim B+dim C)
    (hT : toric J = toric B+toric C)
    (hB : dim B = toric B+abelian B)
    (hC : dim C = toric C+abelian C) :
    toric B = dim B ∧ toric C = dim C ∧ abelian B = 0 ∧ abelian C = 0 :=
  abelian_parts_vanish _ _ _ _ _ _ _ _ hD hT hJ hB hC

end PaperIIClean.Manuscript.ToricFactor
#print axioms PaperIIClean.Manuscript.ToricFactor.subquotient_totally_toric


/-! Naturality of the finite-level Raynaud period boundary, for the
actual quotient homomorphisms used in the integral Tate sequence.
The geometric uniformization and descent still have to be instantiated. -/
namespace PaperIIClean.Manuscript.RaynaudNaturality
open PaperIIClean.Module56
variable {T B : Type*} [AddCommGroup T] [AddCommGroup B]

def torsionAction (f : B →+ B) (n : ℕ) (b : torsion B n) : torsion B n :=
  ⟨f b, by change n • f (b : B) = 0; rw [← map_nsmul,b.property,map_zero]⟩

def latticeAction (Y : AddSubgroup T) (f : T →+ T)
    (hf : ∀ y ∈ Y, f y ∈ Y) : Y →+ Y where
  toFun y := ⟨f (y : T),hf (y : T) y.property⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f (x : T) (y : T))

def periodAction (Y : AddSubgroup T) (f : T →+ T)
    (hf : ∀ y ∈ Y, f y ∈ Y) (n : ℕ) :
    (Y ⧸ multiples Y n) →+ (Y ⧸ multiples Y n) :=
  QuotientAddGroup.map _ _ (latticeAction Y f hf) (by
    rintro y ⟨z,hz⟩
    refine ⟨latticeAction Y f hf z,?_⟩
    rw [← map_nsmul,hz])

/-- Equivariance is a consequence of the defining lift, not an
additional assertion about the period boundary. -/
theorem boundary_natural (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q)
    (f : T →+ T) (g : B →+ B)
    (hf : ∀ y ∈ Y, f y ∈ Y) (hc : ∀ t, q (f t) = g (q t))
    (n : ℕ) (b : torsion B n) :
    periodAction Y f hf n (boundaryHom q Y hker hq n b) =
      boundaryHom q Y hker hq n (torsionAction g n b) := by
  obtain ⟨t,ht⟩ := hq (b : B)
  have ht' : q (f t) = (torsionAction g n b : B) := by
    change q (f t) = g (b : B)
    rw [hc,ht]
  change periodAction Y f hf n (boundary q Y hker hq n b) =
    boundary q Y hker hq n (torsionAction g n b)
  rw [boundary_lift q Y hker hq n b t ht,
    boundary_lift q Y hker hq n (torsionAction g n b) (f t) ht']
  change ((latticeAction Y f hf (period q Y hker n t _)) : Y ⧸ multiples Y n) =
    (period q Y hker n (f t) _ : Y ⧸ multiples Y n)
  congr 1
  apply Subtype.ext
  change f (n • t) = n • f t
  exact map_nsmul f n t

end PaperIIClean.Manuscript.RaynaudNaturality
#print axioms PaperIIClean.Manuscript.RaynaudNaturality.boundary_natural


/-! Pass finite-level naturality to the actual compatible systems.
The induced period completion action is characterized at every level,
and the descended kernel is preserved. -/
namespace PaperIIClean.Manuscript.RaynaudNaturality
open PaperIIClean.Module56 PaperIIClean.Module87 PaperIIClean.Module88
noncomputable section
variable {T B : Type*} [AddCommGroup T] [AddCommGroup B]

theorem torsionAction_transition (g : B →+ B) (p n : ℕ)
    (b : torsion B (p^(n+1))) :
    torsionTransition B p n (torsionAction g (p^(n+1)) b) =
      torsionAction g (p^n) (torsionTransition B p n b) := by
  apply Subtype.ext
  exact (map_nsmul g p (b : B)).symm

def tateAction (g : B →+ B) (p : ℕ) : TateGroup B p →+ TateGroup B p :=
  limitMap (A := fun n => ↥(torsion B (p^n)))
    (B := fun n => ↥(torsion B (p^n)))
    (torsionTransition B p) (torsionTransition B p)
    (fun n => {
      toFun := torsionAction g (p^n)
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun x y => Subtype.ext (map_add g (x : B) (y : B)) })
    (torsionAction_transition g p)

theorem periodMap_natural_at_level (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q)
    (f : T →+ T) (g : B →+ B)
    (hf : ∀ y ∈ Y, f y ∈ Y) (hc : ∀ t, q (f t) = g (q t))
    (p : ℕ) (b : TateGroup B p) (n : ℕ) :
    (periodMap q Y hker hq p (tateAction g p b)).val n =
      periodAction Y f hf (p^n) ((periodMap q Y hker hq p b).val n) := by
  change boundaryHom q Y hker hq (p^n) (torsionAction g (p^n) (b.val n)) =
    periodAction Y f hf (p^n) (boundaryHom q Y hker hq (p^n) (b.val n))
  exact (boundary_natural q Y hker hq f g hf hc (p^n) (b.val n)).symm

theorem period_kernel_preserved (q : T →+ B) (Y : AddSubgroup T)
    (hker : ∀ t, q t = 0 ↔ t ∈ Y) (hq : Function.Surjective q)
    (f : T →+ T) (g : B →+ B)
    (hf : ∀ y ∈ Y, f y ∈ Y) (hc : ∀ t, q (f t) = g (q t))
    (p : ℕ) (b : TateGroup B p) (hb : periodMap q Y hker hq p b = 0) :
    periodMap q Y hker hq p (tateAction g p b) = 0 := by
  apply Subtype.ext
  funext n
  rw [periodMap_natural_at_level q Y hker hq f g hf hc p b n,hb]
  exact map_zero (periodAction Y f hf (p^n))

end
end PaperIIClean.Manuscript.RaynaudNaturality
#print axioms PaperIIClean.Manuscript.RaynaudNaturality.periodMap_natural_at_level
#print axioms PaperIIClean.Manuscript.RaynaudNaturality.period_kernel_preserved


/-! The character-lattice part of torus splitting. A compact residue
Galois group acting continuously on a finite-rank discrete integral
lattice has open kernel and finite quotient. This does not construct
the character functor or a Neron model. -/
namespace PaperIIClean.Manuscript.ToricFactor
noncomputable section
variable {G X I : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup X] [Module ℤ X] [TopologicalSpace X] [DiscreteTopology X]
  [Finite I]

theorem character_lattice_open_kernel
    (b : Module.Basis I ℤ X) (rho : G →* (X ≃ₗ[ℤ] X))
    (hc : ∀ i : I, Continuous (fun g : G => rho g (b i))) :
    IsOpen (rho.ker : Set G) := by
  let e : G → I → X := fun g i => rho g (b i)
  have he : Continuous e := continuous_pi hc
  have hset : (rho.ker : Set G) = e ⁻¹' ({(fun i : I => b i)} : Set (I → X)) := by
    ext g
    change rho g = 1 ↔ e g ∈ ({(fun i : I => b i)} : Set (I → X))
    rw [Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      change rho g (b i) = b i
      rw [h]
      rfl
    · intro h
      apply LinearEquiv.toLinearMap_injective
      apply b.ext
      intro i
      exact congrFun h i
  rw [hset]
  exact (isOpen_discrete _).preimage he

theorem character_lattice_finite_splitting_quotient
    (b : Module.Basis I ℤ X) (rho : G →* (X ≃ₗ[ℤ] X))
    (hc : ∀ i : I, Continuous (fun g : G => rho g (b i))) :
    IsOpen (rho.ker : Set G) ∧ Finite (G ⧸ rho.ker) ∧
      ∀ g ∈ rho.ker, ∀ x : X, rho g x = x := by
  have hopen := character_lattice_open_kernel b rho hc
  letI : DiscreteTopology (G ⧸ rho.ker) := QuotientGroup.discreteTopology hopen
  refine ⟨hopen,finite_of_compact_of_discrete,?_⟩
  intro g hg x
  have h : rho g = 1 := hg
  rw [h]
  rfl

end
end PaperIIClean.Manuscript.ToricFactor
#print axioms PaperIIClean.Manuscript.ToricFactor.character_lattice_finite_splitting_quotient


/-! The finite splitting extension of the actual residue Galois
character lattice. This uses infinite Galois theory to realize the
open normal kernel by a finite Galois field, not just a finite group.
The identification of the character lattice with that of a torus
of the Neron special fibre is still geometric input. -/
namespace PaperIIClean.Manuscript.ToricFactor
noncomputable section
variable {k M X I : Type*} [Field k] [Field M] [Algebra k M] [IsGalois k M]
  [AddCommGroup X] [Module ℤ X] [TopologicalSpace X] [DiscreteTopology X]
  [Finite I]

theorem character_lattice_finite_galois_field
    (b : Module.Basis I ℤ X)
    (rho : (M ≃ₐ[k] M) →* (X ≃ₗ[ℤ] X))
    (hc : ∀ i : I, Continuous (fun g : M ≃ₐ[k] M => rho g (b i))) :
    ∃ L : IntermediateField k M,
      FiniteDimensional k L ∧ IsGalois k L ∧ L.fixingSubgroup = rho.ker ∧
      ∀ g ∈ L.fixingSubgroup, ∀ x : X, rho g x = x := by
  have h := character_lattice_finite_splitting_quotient b rho hc
  let H : ClosedSubgroup (M ≃ₐ[k] M) :=
    ⟨rho.ker, rho.ker.isClosed_of_isOpen h.1⟩
  let L := IntermediateField.fixedField rho.ker
  have hfix : L.fixingSubgroup = rho.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hf : FiniteDimensional k L ∧ IsGalois k L :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
      ⟨by rw [hfix]; exact h.1, by rw [hfix]; infer_instance⟩
  refine ⟨L,hf.1,hf.2,hfix,?_⟩
  intro g hg x
  exact h.2.2 g (hfix ▸ hg) x

end
end PaperIIClean.Manuscript.ToricFactor
#print axioms PaperIIClean.Manuscript.ToricFactor.character_lattice_finite_galois_field


/-! Pullback and norm for a finite cover, or inclusion and an
isogeny retraction, give a factor on geometric points when their
composite is multiplication by n. We prove the decomposition and
finite-kernel argument for the actual homomorphisms. This is not
a construction of a Picard variety or a scheme-theoretic isogeny. -/
namespace PaperIIClean.Manuscript.ToricFactor
noncomputable section
variable {J B : Type*} [AddCommGroup J] [AddCommGroup B]

def factorSum (pull : B →+ J) (push : J →+ B) :
    (B × push.ker) →+ J where
  toFun x := pull x.1 + x.2
  map_zero' := by simp
  map_add' x y := by
    change pull (x.1+y.1) + ((x.2 : J)+(y.2 : J)) =
      (pull x.1+(x.2 : J))+(pull y.1+(y.2 : J))
    rw [map_add]
    abel

theorem factor_sum_surjective (pull : B →+ J) (push : J →+ B) (n : ℕ)
    (hcomp : ∀ b, push (pull b) = n • b)
    (hdiv : Function.Surjective (fun b : B => n • b)) :
    Function.Surjective (factorSum pull push) := by
  intro j
  obtain ⟨b,hb⟩ := hdiv (push j)
  change n • b = push j at hb
  have hc : j-pull b ∈ push.ker := by
    change push (j-pull b) = 0
    rw [map_sub,hcomp,hb,sub_self]
  refine ⟨(b,⟨j-pull b,hc⟩),?_⟩
  change pull b+(j-pull b)=j
  abel

theorem factor_sum_finite_kernel (pull : B →+ J) (push : J →+ B) (n : ℕ)
    (hcomp : ∀ b, push (pull b) = n • b)
    [Finite {b : B // n • b = 0}] :
    Finite (factorSum pull push).ker := by
  let f : (factorSum pull push).ker → {b : B // n • b = 0} := fun x =>
    ⟨x.val.1,by
      have h : pull x.val.1+(x.val.2 : J)=0 := x.property
      have hh := congrArg push h
      rw [map_add,map_zero,hcomp] at hh
      have hzero : push (x.val.2 : J)=0 := x.val.2.property
      simpa only [hzero,add_zero] using hh⟩
  apply Finite.of_injective f
  intro x y h
  have he : x.val.1 = y.val.1 := congrArg Subtype.val h
  have hx : pull x.val.1+(x.val.2 : J)=0 := x.property
  have hy : pull y.val.1+(y.val.2 : J)=0 := y.property
  rw [he] at hx
  apply Subtype.ext
  apply Prod.ext he
  apply Subtype.ext
  exact add_left_cancel (hx.trans hy.symm)

theorem pull_push_factor_on_points
    (pull : B →+ J) (push : J →+ B) (n : ℕ)
    (hcomp : ∀ b, push (pull b) = n • b)
    (hdiv : Function.Surjective (fun b : B => n • b))
    [Finite {b : B // n • b = 0}] :
    Function.Surjective push ∧
      Function.Surjective (factorSum pull push) ∧
      Finite (factorSum pull push).ker := by
  refine ⟨?_,factor_sum_surjective pull push n hcomp hdiv,
    factor_sum_finite_kernel pull push n hcomp⟩
  intro b
  obtain ⟨c,hc⟩ := hdiv b
  exact ⟨pull c,(hcomp c).trans hc⟩

end
end PaperIIClean.Manuscript.ToricFactor
#print axioms PaperIIClean.Manuscript.ToricFactor.pull_push_factor_on_points


/-! The invariant and anti-invariant factors of the Euler involution
on geometric Jacobian points. The norm and anti-norm are constructed
from the involution itself. Divisibility by two and finite two-torsion
are the usual geometric-point properties of an abelian variety in
characteristic zero. The result below is a point-group decomposition;
the connected abelian subvarieties and Picard functor still need to
be identified geometrically. -/
namespace PaperIIClean.Manuscript.ToricFactor
noncomputable section
variable {J : Type*} [AddCommGroup J]

def involutionPlus (c : J →+ J) : AddSubgroup J where
  carrier := {x | c x = x}
  zero_mem' := map_zero c
  add_mem' := by intro x y hx hy; change c (x+y)=x+y; rw [map_add,hx,hy]
  neg_mem' := by intro x hx; change c (-x) = -x; rw [map_neg,hx]

def involutionMinus (c : J →+ J) : AddSubgroup J where
  carrier := {x | c x = -x}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change c (x+y)=-(x+y); rw [map_add,hx,hy,neg_add_rev]; abel
  neg_mem' := by intro x hx; change c (-x) = -(-x); rw [map_neg,hx]

def involutionSum (c : J →+ J) :
    (involutionPlus c × involutionMinus c) →+ J where
  toFun x := (x.1 : J)+(x.2 : J)
  map_zero' := by simp
  map_add' x y := by
    change ((x.1 : J)+(y.1 : J))+((x.2 : J)+(y.2 : J)) =
      ((x.1 : J)+(x.2 : J))+((y.1 : J)+(y.2 : J))
    abel

theorem involution_norm_antinorm (c : J →+ J) (hc : ∀ x, c (c x)=x)
    (x : J) : x+c x ∈ involutionPlus c ∧ x-c x ∈ involutionMinus c := by
  constructor
  · change c (x+c x)=x+c x
    rw [map_add,hc,add_comm]
  · change c (x-c x)=-(x-c x)
    rw [map_sub,hc]
    abel

theorem involution_sum_surjective (c : J →+ J) (hc : ∀ x, c (c x)=x)
    (hdiv : Function.Surjective (fun x : J => (2:ℕ) • x)) :
    Function.Surjective (involutionSum c) := by
  intro x
  obtain ⟨y,hy⟩ := hdiv x
  change (2:ℕ) • y = x at hy
  obtain ⟨hp,hm⟩ := involution_norm_antinorm c hc y
  refine ⟨(⟨y+c y,hp⟩,⟨y-c y,hm⟩),?_⟩
  change y+c y+(y-c y)=x
  rw [← hy,two_nsmul]
  abel

theorem involution_sum_finite_kernel (c : J →+ J)
    [Finite {x : J // (2:ℕ) • x = 0}] :
    Finite (involutionSum c).ker := by
  let f : (involutionSum c).ker → {x : J // (2:ℕ) • x = 0} := fun x =>
    ⟨x.val.1,by
      have h : (x.val.1 : J)+(x.val.2 : J)=0 := x.property
      have hp : c (x.val.1 : J) = (x.val.1 : J) := x.val.1.property
      have hm : c (x.val.2 : J) = -(x.val.2 : J) := x.val.2.property
      have hh := congrArg c h
      rw [map_add,map_zero,hp,hm] at hh
      rw [two_nsmul]
      calc
        (x.val.1 : J)+(x.val.1 : J) =
            ((x.val.1 : J)+(x.val.2 : J))+((x.val.1 : J)-(x.val.2 : J)) := by abel
        _ = 0 := by rw [h,sub_eq_add_neg,hh,zero_add]⟩
  apply Finite.of_injective f
  intro x y h
  have he : (x.val.1 : J) = (y.val.1 : J) := by
    have hh := congrArg (fun z : {z : J // (2:ℕ) • z = 0} => z.val) h
    exact hh
  have hx : (x.val.1 : J)+(x.val.2 : J)=0 := x.property
  have hy : (y.val.1 : J)+(y.val.2 : J)=0 := y.property
  rw [he] at hx
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext he
  · exact Subtype.ext (add_left_cancel (hx.trans hy.symm))

theorem involution_factor_on_points (c : J →+ J) (hc : ∀ x, c (c x)=x)
    (hdiv : Function.Surjective (fun x : J => (2:ℕ) • x))
    [Finite {x : J // (2:ℕ) • x = 0}] :
    Function.Surjective (involutionSum c) ∧ Finite (involutionSum c).ker :=
  ⟨involution_sum_surjective c hc hdiv,involution_sum_finite_kernel c⟩

end
end PaperIIClean.Manuscript.ToricFactor
#print axioms PaperIIClean.Manuscript.ToricFactor.involution_factor_on_points


/-! Scheme-theoretic factor prerequisites. The kernel is the actual
scheme fibre over a specified identity section. These results apply
to the eventual Jacobian norm and pullback maps; they do not assume
that a point-group decomposition proves a geometric isogeny. -/
namespace PaperIIClean.Manuscript.ToricFactor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
variable {S J B : Scheme.{u}} (pull : B ⟶ J) (push : J ⟶ B)
variable (zeroB : S ⟶ B)

def schemeNormKernel : Scheme := pullback push zeroB

def schemeNormKernelInclusion : schemeNormKernel push zeroB ⟶ J :=
  pullback.fst push zeroB

def schemeNormKernelStructure : schemeNormKernel push zeroB ⟶ S :=
  pullback.snd push zeroB

theorem scheme_norm_kernel_commutes :
    schemeNormKernelInclusion push zeroB ≫ push =
      schemeNormKernelStructure push zeroB ≫ zeroB :=
  pullback.condition

set_option backward.isDefEq.respectTransparency false in
theorem scheme_norm_kernel_closed [IsClosedImmersion zeroB] :
    IsClosedImmersion (schemeNormKernelInclusion push zeroB) := by
  change IsClosedImmersion (Limits.pullback.fst push zeroB)
  exact MorphismProperty.pullback_fst push zeroB (show IsClosedImmersion zeroB from inferInstance)

set_option backward.isDefEq.respectTransparency false in
theorem scheme_norm_kernel_proper [IsProper push] :
    IsProper (schemeNormKernelStructure push zeroB) := by
  change IsProper (Limits.pullback.snd push zeroB)
  exact MorphismProperty.pullback_snd push zeroB (show IsProper push from inferInstance)

theorem scheme_pull_finite_of_composite (mulN : B ⟶ B)
    (h : pull ≫ push = mulN) [IsFinite mulN] [IsSeparated push] :
    IsFinite pull := by
  letI : IsFinite (pull ≫ push) := h.symm ▸ inferInstance
  exact IsFinite.of_comp pull push

theorem scheme_pull_kernel_finite (zeroJ : S ⟶ J) (mulN : B ⟶ B)
    (h : pull ≫ push = mulN) [IsFinite mulN] [IsSeparated push] :
    IsFinite (pullback.snd pull zeroJ) := by
  letI : IsFinite pull := scheme_pull_finite_of_composite pull push mulN h
  infer_instance

end
end PaperIIClean.Manuscript.ToricFactor
#print axioms PaperIIClean.Manuscript.ToricFactor.scheme_norm_kernel_commutes
#print axioms PaperIIClean.Manuscript.ToricFactor.scheme_norm_kernel_closed
#print axioms PaperIIClean.Manuscript.ToricFactor.scheme_norm_kernel_proper
#print axioms PaperIIClean.Manuscript.ToricFactor.scheme_pull_finite_of_composite
#print axioms PaperIIClean.Manuscript.ToricFactor.scheme_pull_kernel_finite


/-! Priority group D, manuscript #16 and #34: the scheme norm
kernel has the universal factorization property, on every test
scheme. This is a scheme-level statement, not merely a statement on
geometric points. The norm must still be constructed on Picard
varieties, and the connected abelian factor and reduction properties
must be proved. -/
namespace PaperIIClean.Manuscript.ToricFactor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
variable {S J B T : Scheme.{u}} (push : J ⟶ B) (zeroB : S ⟶ B)

theorem scheme_norm_kernel_factorization
    (f : T ⟶ J) (t : T ⟶ S) (h : f ≫ push = t ≫ zeroB) :
    ∃! lift : T ⟶ schemeNormKernel push zeroB,
      lift ≫ schemeNormKernelInclusion push zeroB = f ∧
      lift ≫ schemeNormKernelStructure push zeroB = t := by
  refine ⟨pullback.lift f t h, ⟨?_,?_⟩, ?_⟩
  · exact pullback.lift_fst f t h
  · exact pullback.lift_snd f t h
  · intro v hv
    apply pullback.hom_ext
    · exact hv.1.trans (pullback.lift_fst f t h).symm
    · exact hv.2.trans (pullback.lift_snd f t h).symm

end
end PaperIIClean.Manuscript.ToricFactor
#print axioms PaperIIClean.Manuscript.ToricFactor.scheme_norm_kernel_factorization
