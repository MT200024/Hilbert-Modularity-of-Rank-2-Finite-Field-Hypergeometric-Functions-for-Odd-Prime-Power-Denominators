import PaperIIClean.GPRVDatumArithmetic

/-!
# Paper II — Euler exponent gcd condition (Step 5)

The shifted rank-two datum is `(m/N, -m/N; 0, 0)`.
In GPRV Definition 8.2 its Euler exponents are
`A = m`, `B = N - m`, `C = N + m`, `D = -N`.
The parameter exponents can be reduced modulo `N` as in GPRV Remark 8.3.

This module checks `gcd(N, A, B, C) = 1` using the existing
proof of `Coprime m N`. It does **not** formalize geometric
irreducibility of the Euler curve or the full GPRV Lemma 8.5.
-/

namespace PaperIIClean

/-- First Euler exponent for the shifted parameter tuple. -/
def Parameters.eulerA (d : Parameters) : ℕ := d.m

/-- Second Euler exponent, nonnegative since `m < N`. -/
def Parameters.eulerB (d : Parameters) : ℕ := d.N - d.m

/-- Third Euler exponent for GPRV Definition 8.2. -/
def Parameters.eulerC (d : Parameters) : ℕ := d.N + d.m

/-- The concrete Euler exponent gcd condition in GPRV Lemma 8.5. -/
theorem Parameters.eulerExponentGcd_eq_one (d : Parameters) :
    Nat.gcd (Nat.gcd (Nat.gcd d.N d.eulerA) d.eulerB) d.eulerC = 1 := by
  have hcop : Nat.Coprime d.N d.m := d.m_coprime_N.symm
  change Nat.gcd d.N d.m = 1 at hcop
  dsimp [Parameters.eulerA, Parameters.eulerB, Parameters.eulerC]
  rw [hcop]
  simp

/-- The two numerical criteria used in the irreducibility argument.
This result is arithmetic only; no Euler curve is constructed here. -/
theorem Parameters.gprvNumericalIrreducibilityCriteria (d : Parameters) :
    (Nat.lcm ((0 : ℚ) - d.shiftedTopB).den
      (Nat.lcm (d.shiftedTopB - 0).den (d.shiftedTopA - 0).den) = d.N) ∧
    (Nat.gcd (Nat.gcd (Nat.gcd d.N d.eulerA) d.eulerB) d.eulerC = 1) := by
  exact ⟨d.shiftedDifferences_lcm_eq, d.eulerExponentGcd_eq_one⟩

end PaperIIClean
