import PaperIIClean.GPRVNonPower
import PaperIIClean.Parameters
import PaperIIClean.GPRVDatumArithmetic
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

/-! The actual labelled Euler Kummer equation has radicand R(x)^m,
not merely R(x). Its x-adic order is m, which is prime to p.
This proves irreducibility over any constant field, in particular
over the algebraic closure of the generic parameter field. -/
namespace PaperIIClean.Manuscript.GPRVApplicability

theorem labelled_euler_nonpower (K : Type*) [Field K] (xi : K)
    (p m : ℕ) (hp : Nat.Prime p) (hm : Nat.Coprime m p)
    (g : RatFunc K) :
    g^p ≠ (RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) / (1 - RatFunc.X))^m := by
  intro h
  let v := RatFunc.polynomialValuationX K
  have hv := congrArg (fun t : RatFunc K => v t) h
  rw [map_pow, map_pow] at hv
  have hR : v (RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) / (1 - RatFunc.X)) =
      WithZero.exp (-1 : ℤ) := Step9.euler_value K xi
  rw [hR] at hv
  have hlog := congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) hv
  rw [WithZero.log_pow, WithZero.log_pow, WithZero.log_exp] at hlog
  simp only [nsmul_eq_mul, mul_neg, mul_one] at hlog
  have hd : (p : ℤ) ∣ (m : ℤ) := by
    refine ⟨- WithZero.log (v g), ?_⟩
    rw [mul_neg,hlog,neg_neg]
  have hdn : p ∣ m := by exact_mod_cast hd
  exact (hp.coprime_iff_not_dvd.mp hm.symm) hdn

theorem labelled_euler_irreducible (K : Type*) [Field K] (xi : K)
    (p a m : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hm : Nat.Coprime m p) :
    Irreducible ((Polynomial.X : Polynomial (RatFunc K))^(p^a) -
      Polynomial.C ((RatFunc.X * (1 - RatFunc.C xi * RatFunc.X) / (1 - RatFunc.X))^m)) := by
  apply (X_pow_sub_C_irreducible_iff_of_prime_pow_of_ne_two hp hp2 ha).2
  exact labelled_euler_nonpower K xi p m hp hm

/-- Generic specialization parameter z, with algebraically closed
constant field over Q(z), and the labelled normalized Euler equation. -/
theorem generic_labelled_euler_irreducible (d : Parameters) :
    Irreducible
      ((Polynomial.X : Polynomial (RatFunc (AlgebraicClosure (RatFunc ℚ))))^d.N -
        Polynomial.C ((RatFunc.X * (1 -
          RatFunc.C (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) RatFunc.X) *
          RatFunc.X) / (1 - RatFunc.X))^d.m)) := by
  exact labelled_euler_irreducible (AlgebraicClosure (RatFunc ℚ))
    (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) RatFunc.X)
    d.p d.a d.m d.p_prime d.p_ne_two (by have h := d.a_positive; omega) d.m_coprime_p

end PaperIIClean.Manuscript.GPRVApplicability
#print axioms PaperIIClean.Manuscript.GPRVApplicability.labelled_euler_nonpower
#print axioms PaperIIClean.Manuscript.GPRVApplicability.labelled_euler_irreducible
#print axioms PaperIIClean.Manuscript.GPRVApplicability.generic_labelled_euler_irreducible

/-! GPRV Definition 8.2 and Remark 8.3: for the shifted datum
(m/N,-m/N;0,0), the exponents are (m,N-m,N+m,-N).
Use the equivalent representative D=0 modulo N. Prove the actual
Euler binomial's irreducibility directly, over any field of constants;
this is stronger than proving only the normalized Euler equation.
The generic constant field is the algebraic closure of Q(z). -/
namespace PaperIIClean.Manuscript.GPRVApplicability
noncomputable section

def gprvEulerRadicand (K : Type*) [Field K] (z : K) (N m : ℕ) : RatFunc K :=
  RatFunc.X^m * (1 - RatFunc.X)^(N-m) * (1 - RatFunc.C z * RatFunc.X)^(N+m)

theorem gprvEulerRadicand_value (K : Type*) [Field K] (z : K) (N m : ℕ) :
    RatFunc.polynomialValuationX K (gprvEulerRadicand K z N m) =
      (WithZero.exp (-1 : ℤ))^m := by
  let v := RatFunc.polynomialValuationX K
  change v (RatFunc.X^m * (1 - RatFunc.X)^(N-m) *
    (1 - RatFunc.C z * RatFunc.X)^(N+m)) = _
  have hx : v RatFunc.X = WithZero.exp (-1 : ℤ) := Step9.x_value K
  have hlt : v RatFunc.X < 1 := by
    rw [hx, WithZero.exp_lt_one_iff]
    decide
  have hc : v (RatFunc.C z) ≤ 1 := by
    change v (algebraMap K (RatFunc K) z) ≤ 1
    first | exact Valuation.IsTrivialOn.valuation_algebraMap_le_one v z | exact?
  have hcx : v (RatFunc.C z * RatFunc.X) < v 1 := by
    rw [map_mul,map_one]
    calc
      v (RatFunc.C z) * v RatFunc.X ≤ 1 * v RatFunc.X := by gcongr
      _ = v RatFunc.X := one_mul _
      _ < 1 := hlt
  have hnum : v (1 - RatFunc.C z * RatFunc.X) = 1 := by
    rw [v.map_sub_eq_of_lt_left hcx,map_one]
  have hden : v (1 - RatFunc.X) = 1 := by
    have h : v RatFunc.X < v 1 := by simpa using hlt
    rw [v.map_sub_eq_of_lt_left h,map_one]
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,hx,hnum,hden,one_pow,one_pow,mul_one,mul_one]

theorem gprvEuler_nonpower (K : Type*) [Field K] (z : K)
    (p N m : ℕ) (hp : Nat.Prime p) (hm : Nat.Coprime m p)
    (g : RatFunc K) :
    g^p ≠ gprvEulerRadicand K z N m := by
  intro h
  let v := RatFunc.polynomialValuationX K
  have hv := congrArg (fun t : RatFunc K => v t) h
  rw [map_pow, gprvEulerRadicand_value] at hv
  have hlog := congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) hv
  rw [WithZero.log_pow,WithZero.log_pow,WithZero.log_exp] at hlog
  simp only [nsmul_eq_mul,mul_neg,mul_one] at hlog
  have hd : (p : ℤ) ∣ (m : ℤ) := by
    refine ⟨- WithZero.log (v g), ?_⟩
    rw [mul_neg,hlog,neg_neg]
  have hdn : p ∣ m := by exact_mod_cast hd
  exact (hp.coprime_iff_not_dvd.mp hm.symm) hdn

theorem gprvEuler_irreducible (K : Type*) [Field K] (z : K)
    (p a m : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hm : Nat.Coprime m p) :
    Irreducible ((Polynomial.X : Polynomial (RatFunc K))^(p^a) -
      Polynomial.C (gprvEulerRadicand K z (p^a) m)) := by
  apply (X_pow_sub_C_irreducible_iff_of_prime_pow_of_ne_two hp hp2 ha).2
  exact gprvEuler_nonpower K z p (p^a) m hp hm

/-- Condition (Irr) on the Euler binomial of the generic datum, in the
representative D=0 allowed by GPRV Remark 8.3. No specialization xi is used. -/
theorem gprv_generic_euler_irreducible
    (p a m : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hm : Nat.Coprime m p) :
    Irreducible ((Polynomial.X : Polynomial (RatFunc (AlgebraicClosure (RatFunc ℚ))))^(p^a) -
      Polynomial.C (gprvEulerRadicand (AlgebraicClosure (RatFunc ℚ))
        (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) RatFunc.X) (p^a) m)) :=
  gprvEuler_irreducible (AlgebraicClosure (RatFunc ℚ))
    (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) RatFunc.X)
    p a m hp hp2 ha hm

end
end PaperIIClean.Manuscript.GPRVApplicability
#print axioms PaperIIClean.Manuscript.GPRVApplicability.gprvEulerRadicand_value
#print axioms PaperIIClean.Manuscript.GPRVApplicability.gprvEuler_nonpower
#print axioms PaperIIClean.Manuscript.GPRVApplicability.gprv_generic_euler_irreducible

/-! Assembly of all datum conditions of GPRV Theorem 9.2 for the
manuscript lemma (genericity, integral sums, (Irr), stabilizer and
fixed field). Uses the exact GPRV binomial in the D=0 representative.
The specialization parameter in the existing Parameters interface
is not used. This proves applicability, not the external descent theorem. -/
namespace PaperIIClean.Manuscript.GPRVApplicability
open NumberField
noncomputable section

local instance (d : Parameters) : NeZero d.N := ⟨by
  have hm := d.m_positive
  have hlt : d.m < d.N := d.m_lt_power
  omega⟩

theorem gprv_applicability_assembled (d : Parameters)
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {d.N} ℚ F] :
    d.gprvArithmeticConditions ∧
    Irreducible ((Polynomial.X : Polynomial (RatFunc (AlgebraicClosure (RatFunc ℚ))))^d.N -
      Polynomial.C (gprvEulerRadicand (AlgebraicClosure (RatFunc ℚ))
        (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) RatFunc.X) d.N d.m)) ∧
    ∃ H : Subgroup (F ≃ₐ[ℚ] F),
      (∀ s : F ≃ₐ[ℚ] F, s ∈ H ↔
        IsCyclotomicExtension.Rat.galEquivZMod d.N F s ∈ shiftedTopStabilizer d.mUnit) ∧
      IntermediateField.fixedField H =
        IntermediateField.adjoin ℚ
          ({IsCyclotomicExtension.zeta d.N ℚ F +
            (IsCyclotomicExtension.zeta d.N ℚ F)⁻¹} : Set F) := by
  have hN : 2 ≤ d.N := by
    have hm := d.m_positive
    have hlt : d.m < d.N := d.m_lt_power
    omega
  have ha : d.a ≠ 0 := by
    have h := d.a_positive
    omega
  exact ⟨d.gprvArithmeticConditions_proved,
    gprv_generic_euler_irreducible d.p d.a d.m d.p_prime d.p_ne_two ha d.m_coprime_p,
    galois_stabilizer_fixed_field d.N hN F d.mUnit⟩

end
end PaperIIClean.Manuscript.GPRVApplicability
#print axioms PaperIIClean.Manuscript.GPRVApplicability.gprv_applicability_assembled
