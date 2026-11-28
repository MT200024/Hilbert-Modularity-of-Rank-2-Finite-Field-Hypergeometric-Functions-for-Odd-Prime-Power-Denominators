# Module 8 — Residual involution and quadratic descent

Source: the November 24, 2026 LaTeX manuscript, `Pasted text.txt`.

| Manuscript location | Lean declaration | Scope |
|---|---|---|
| `prop:direct-residual`, trace 2 and determinant 1; `thm:input-CBN` | `residual_polynomial` | Polynomial identity using the stated trace and determinant, not construction of a characteristic polynomial of an actual representation. |
| `prop:direct-residual`, normal subgroup fixed-vector argument | `normal_fixed_preserved` | Fixed vectors are preserved by the group, assuming the explicit conjugation-closure property. |
| `prop:direct-residual`, quotient of order two | `action_sq`, `involution_trace_zero`, `involution_polynomial` | Coordinate identities for a two-dimensional involution with determinant -1. |
| Same, diagonalization in odd characteristic | `eigenvectors_b`, `eigenvectors_c`, `involution_eigenbasis_coordinates`, `eigenbasis_spans` | Explicit eigenvectors of opposite signs, nonzero column determinant, and coordinate spanning. The proof assumes 2 is nonzero. No Mathlib Basis or representation equivalence is constructed. |
| `rem:descent-choice`, `prop:direct-residual` | `quadratic_twist_swap`, `quadratic_self_inverse` | Pointwise scalar character identities, not a global Galois representation twist or dual isomorphism. |

## Not yet formalized

The stable lattice construction, reduction of the determinant, geometric trace comparison, Chebotarev and Brauer–Nesbitt, the passage from the trivial restriction's composition factors to fixed vectors in each simple constituent, and the factorization through the actual quadratic Galois quotient remain outstanding. The equality of ratio fields and local decomposition-group assertion in `lem:ratio-field` are not proved by this module. The field and involution hypotheses are explicit theorem assumptions, not global axioms. The file does not claim the full proposition or the main theorem.

## Verification

11 theorem declarations, 2 coordinate definitions, and 11 `#print axioms` commands. No proof placeholders or custom axiom declarations in the source. Static review only; Lean is not installed in the current generation environment. Compile and audit locally on the pinned Lean 4.34.0 project before treating the module as verified. The file uses narrower imports than `import Mathlib` and does not alter previous modules or project configuration. The improvement in build time has not been measured.
