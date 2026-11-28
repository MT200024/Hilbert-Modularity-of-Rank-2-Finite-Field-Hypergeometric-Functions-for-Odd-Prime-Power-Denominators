# Module 10 — Cusp rescaling and reduction

Authoritative source: November 24, 2026 manuscript (`Pasted text.txt`), lines 2160–2240, 2290–2340 and 2440–2500 (the twin-splitting, deep-toric and ternary-twin arguments). This is a supporting module, not a formal proof of the full propositions.

| Manuscript argument | Lean declarations | Scope |
|---|---|---|
| `prop:twin-splitting-zero`, `prop:ternary-twins` | `linear_ratio`, `twin_rescale_zero`, `simple_rescale` | Field identities under the given factorization and scaling equations. |
| `thm:deep-toric`, `prop:ternary-twins` | `twin_rescale_one`, `cusp_reflection` | Cusp-one normalization and reflection given Dickson oddness. |
| Normalized products and their reductions | `linear_reduction`, `product_reduction`, `twin_reduction_zero`, `twin_reduction_one`, `simple_reduction` | Reduction under a ring homomorphism to a field. Repeated factors allowed. These are evaluation identities, not a construction of the valuation ring or a coefficientwise polynomial lifting theorem. |
| Residue of each possible integral root | `reduced_twin_root`, `integral_twin_root_residue`, `integral_simple_root_residue`, `opposite_residues`, `twin_derivative_value` | Algebraic residue conditions and nonzero scalar derivative value for the reduced quadratic. No Hensel existence or uniqueness. |
| `eq:twin-depth`, `eq:simple-root-depth` | `twin_displacement_values`, `simple_displacement_value` | Depth equalities conditional on nonzero scaling factors, unit coordinates, unit difference and additive multiplicativity of the supplied valuation. |
| Root count at odd degree | `twin_root_count` | Arithmetic identity only, not an enumeration or exhaustion proof. |

## Outstanding dependencies
- Actual Dickson polynomial factorization, derivative at the exceptional centre, and oddness as used here.
- Construction of the local valuation ring and its residue field; proof that the normalized coefficients lie in the maximal ideal.
- Existence of a finite extension containing the rescaling square roots, and actual Hensel lifting with uniqueness.
- Separation of lifted discs, root enumeration and exhaustion, cluster parity and the geometric toric reduction theorem.

## Audit and build
18 theorems and 18 axiom audit commands. No admitted proofs or custom axioms in the source. Explicit hypotheses are not proofs of the external arithmetic-geometric statements. Module 10 uses `import Mathlib.Tactic` and does not overwrite or depend directly on a local earlier module; the local valuation input and linear ratio identity are repeated for a self-contained supporting file. Source and archive checked statically; no Lean executable is available in the preparation environment. Compilation and audit in Lean 4.34.0 are required. No manuscript changes proposed.
