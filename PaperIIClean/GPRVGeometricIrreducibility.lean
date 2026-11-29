import PaperIIClean.GPRVNonPower
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RepresentationTheory.Irreducible

namespace PaperIIClean.Step10

/-- The Euler Kummer polynomial is irreducible over the rational function field
for every odd prime power of positive exponent. -/
theorem eulerKummer_irreducible (K : Type*) [Field K] (xi : K)
    (p a : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (ha : a ≠ 0) :
    Irreducible
      ((Polynomial.X : Polynomial (RatFunc K)) ^ (p ^ a) -
        Polynomial.C (RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) /
          (1 - RatFunc.X))) := by
  have hnon : ∀ g : RatFunc K,
      g ^ p ≠ RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) /
        (1 - RatFunc.X) :=
    PaperIIClean.Step9.euler_nonpower K xi p hp.two_le
  first
  | exact (irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two hp hp2 ha).2 hnon
  | exact (X_pow_sub_C_irreducible_iff_of_prime_pow_of_ne_two hp hp2 ha).2 hnon

/-- The same polynomial is irreducible after extending the constant field
 to an algebraic closure. The polynomial variable is distinct from RatFunc.X. -/
theorem eulerKummer_irreducible_over_algClosure (K : Type*) [Field K]
    (xi : K) (p a : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (ha : a ≠ 0) :
    Irreducible
      ((Polynomial.X : Polynomial (RatFunc (AlgebraicClosure K))) ^ (p ^ a) -
        Polynomial.C (RatFunc.X *
          (1 - RatFunc.C (algebraMap K (AlgebraicClosure K) xi) * RatFunc.X) /
          (1 - RatFunc.X))) := by
  exact eulerKummer_irreducible (AlgebraicClosure K)
    (algebraMap K (AlgebraicClosure K) xi) p a hp hp2 ha

end PaperIIClean.Step10

#print axioms PaperIIClean.Step10.eulerKummer_irreducible
#print axioms PaperIIClean.Step10.eulerKummer_irreducible_over_algClosure

/-! Module 63: irreducibility transfer on actual Mathlib
representations, rather than only on coordinate vectors.
The GPRV absolute irreducibility input and its geometric comparison
are not proved by these transfer lemmas (lem:B-irreducible). -/
namespace PaperIIClean.Module63
variable {k G H V : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V]

/-- If restriction along a homomorphism is irreducible then the
ambient representation is irreducible. Apply over the algebraic
closure of the coefficient field for the absolute variant. -/
theorem irreducible_of_restriction (rho : Representation k G V) (i : H →* G)
    (h : Representation.IsIrreducible (rho.comp i)) :
    Representation.IsIrreducible rho := by
  let R : Subrepresentation rho → Subrepresentation (rho.comp i) :=
    fun S => ⟨S.toSubmodule, fun g _ hv => S.apply_mem_toSubmodule (i g) hv⟩
  have hbot : R ⊥ = ⊥ := rfl
  have htop : R ⊤ = ⊤ := rfl
  letI : Representation.IsIrreducible (rho.comp i) := h
  refine { toNontrivial := ⟨⟨⊥,⊤,?_⟩⟩, eq_bot_or_eq_top := ?_ }
  · intro he
    exact bot_ne_top (hbot.symm.trans ((congrArg R he).trans htop))
  · intro S
    rcases h.eq_bot_or_eq_top (R S) with hs | hs
    · left
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = (⊥ : Submodule k V)
      exact congrArg (fun A : Subrepresentation (rho.comp i) => A.toSubmodule) hs
    · right
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = (⊤ : Submodule k V)
      exact congrArg (fun A : Subrepresentation (rho.comp i) => A.toSubmodule) hs

/-- Multiplication by a scalar character does not change irreducibility.
The twist is supplied as an actual representation with the given action. -/
theorem irreducible_of_scalar_twist (rho tau : Representation k G V)
    (chi : G →* kˣ) (hrel : ∀ g v, tau g v = (chi g : k) • rho g v)
    (h : Representation.IsIrreducible rho) :
    Representation.IsIrreducible tau := by
  let R : Subrepresentation tau → Subrepresentation rho :=
    fun S => ⟨S.toSubmodule, by
      intro g v hv
      have ht := S.apply_mem_toSubmodule g hv
      rw [hrel] at ht
      have hn : (chi g : k) ≠ 0 := Units.ne_zero _
      have hs := S.toSubmodule.smul_mem (chi g : k)⁻¹ ht
      rw [smul_smul,inv_mul_cancel₀ hn,one_smul] at hs
      exact hs⟩
  have hbot : R ⊥ = ⊥ := rfl
  have htop : R ⊤ = ⊤ := rfl
  letI : Representation.IsIrreducible rho := h
  refine { toNontrivial := ⟨⟨⊥,⊤,?_⟩⟩, eq_bot_or_eq_top := ?_ }
  · intro he
    exact bot_ne_top (hbot.symm.trans ((congrArg R he).trans htop))
  · intro S
    rcases h.eq_bot_or_eq_top (R S) with hs | hs
    · left
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = (⊥ : Submodule k V)
      exact congrArg (fun A : Subrepresentation rho => A.toSubmodule) hs
    · right
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = (⊤ : Submodule k V)
      exact congrArg (fun A : Subrepresentation rho => A.toSubmodule) hs

end PaperIIClean.Module63
#print axioms PaperIIClean.Module63.irreducible_of_restriction
#print axioms PaperIIClean.Module63.irreducible_of_scalar_twist
