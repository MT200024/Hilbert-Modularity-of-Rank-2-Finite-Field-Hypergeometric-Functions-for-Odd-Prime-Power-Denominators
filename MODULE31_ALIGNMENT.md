# Module 31 — Dickson root families and common algebraic scale extension

Authoritative manuscript: `Pasted text(20261127-055550).txt` (SHA256 6a084814b89e29a1bce9ff1ebf9afa766050a0d210796c86d1b6b3adcbb7d72b). Exact index: 56 original numbered statements. The final Module 30 build was inspected and contains 37 clean audits, 8949 jobs, exit code 0. The cumulative declaration count previously reported (549) is provisional and not a manuscript completion metric.

## Scope and theorem statements

`centre_bounds_manuscript` combines both signs of the offset and ordered distance identities in lem:center-bounds. `quadratic_coeff_manuscript` combines both coefficient identities of lem:quadratic-coeff. Both are expressed for actual Valuation K Z^m0, with the nontrivial value at p as input. The normalization of p-adic valuations in the precise original ambient field remains a separate alignment obligation.

`cuspScaleExtension_actual` constructs the simultaneous square-scale equations in the splitting field of the product of quadratics X^2-d/H_i(c_i), after proving the actual coefficients are nonzero. The extension is finite-dimensional by `cuspScaleExtension_finite`. The complementary factors are transported by ring homomorphisms, rather than assumed equal. No extension of a chosen valuation is constructed here.

`twin_scale_data`, `signed_twin`, `signed_simple` discharge strict scale inequalities using the uniform condition 2 b_p <= v(d)-2a. `deep_general` and `deep_ternary` derive this condition from the original cusp hypotheses. The signed convention is false=cusp zero, d=4 xi; true=cusp one, d=-4(1-xi). `CuspRootFamily` records actual roots of the corresponding Dickson polynomial using Option (Fin (N/2) x Bool). The candidate proves injectivity, exact root exhaustion, displacement and pair depths, uniqueness inside each rescaled disc, and exact cross-block distances. `twin_splitting_zero` and `ternary_twins` specialize the assembly; the latter includes the fixed branch point 2, its singleton role at cusp zero, and its pairing with the exceptional root at cusp one.

## Remaining obligations (not hidden)

The algebraic splitting field is constructed, but the passage to a common finite complete discretely valued extension of the original local field, the extension/normalization of the valuation, and adic completeness of its valuation ring are not yet proved. The root-family theorems explicitly assume a valuation ring that is adically complete and that the square scales belong to the same field. Thus they are not yet faithful unconditional proofs of the original twin propositions. The general Hensel input and the geometric cluster-to-toric reduction criterion remain unverified in full. The cumulative report does not certify an exact count of fully aligned original statements. Do not treat declaration count as manuscript coverage.

## Verification

Candidate only: 42 theorem declarations, 13 other named declarations (definitions, abbreviation, structure), 55 matching explicit axiom audits. Generated structure projections are not counted. No Lean executable was present in the preparation container. Public Mathlib splitting-field and polynomial splitting docs were checked, but exact pinned project sources and local compilation remain necessary. No new axioms, admitted proofs, or linter suppression are used in the source. No prior module files are altered. AXLE is deferred as requested.
