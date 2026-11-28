# Module 9 — Cyclotomic centre bounds

Source: the user's authoritative November 24, 2026 LaTeX manuscript, `Pasted text.txt`, section `sec:deep-cusp`. This module is a supporting algebraic formalization, not a replacement for the geometric statements.

| Manuscript label | Lean declarations | Coverage |
|---|---|---|
| `lem:center-bounds` | `centre_offset_factor`, `inverse_difference_factor`, `centre_distance_factor`, `inverse_difference_value`, `centre_offset_value`, `signed_centre_offset_value`, `centre_distance_value` | Field factor identities and valuation identities conditional on additive multiplicativity on nonzero elements, the indicated unit values, and nonvanishing. For the distance use r = zeta^(j-k), s = zeta^(-j-k); inverse difference equality converts the latter to the positive exponent. The identification of those powers and nonvanishing for the manuscript index range remain to be supplied. |
| `lem:center-bounds` | `power_ge_one`, `root_unity_value_bound`, `centre_offset_bound`, `centre_distance_bound` | Rational inequalities for the given numerical root-of-unity valuation formula and its sum/double. The local valuation formula itself is not proved. |
| `lem:quadratic-coeff` | `centre_square_factor`, `quadratic_coefficient_value` | Algebraic denominator identity and valuation arithmetic given the product valuation and centre-square valuation. Differentiation of Dickson polynomials and the other factor being a unit remain to be formalized. |
| `prop:twin-splitting-zero` | `rescaled_linear_factor`, `twin_depth_formula`, `deep_cusp_bound` | Rescaled linear factor, rational depth formula, strict depth comparison for p >= 5 and k >= 2a+1. No existence, uniqueness or enumeration of roots is asserted. |
| `lem:ternary-centers` | `ternary_distance_bound` | 2/3 bound given that one individual value is at most 1/6 and the other at most 1/2. The arithmetic showing that the two exponents cannot both have order three remains to be formalized. |
| `prop:ternary-twins` and the preceding depth-bound remark | `ternary_deep_cusp_bound`, `ternary_boundary` | Numerical strict separation for k >= 2a+2, and equality at the order-three centre for k = 2a+1. No root-lifting theorem is asserted. |

## Audit
- 19 theorems, each with a `#print axioms` command.
- No custom axioms, admitted proofs or placeholders in the source.
- Uses `import Mathlib.Tactic`; no earlier PaperIIClean module is overwritten or imported.
- The rational-valued function `nu` is an abstraction of valuation on nonzero elements, not an implementation of an extended valuation or a constructed p-adic valuation.
- No local Lean executable is available in the preparation environment. All proofs require compilation and axiom audit in the user's Lean 4.34.0 environment. Static checks are not kernel verification.
- No edits to the manuscript are proposed by this module.
