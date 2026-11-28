# Module 19 — Residual Frobenius density

Authoritative source: Paper II, manuscript of 2026-11-24, `Pasted text.txt`.

## Proof content

For a 2-by-2 matrix over a commutative ring, expand the actual Mathlib characteristic polynomial using the determinant of XI-A. Prove its compatibility with coefficient reduction and equivalence of equality of these polynomials with equality of their trace and determinant coefficients. Identify the coordinate invariants from Module 18 with these actual matrix polynomials. Prove cyclicity of coordinate trace and conjugacy invariance for a multiplicative linear action. In a Hausdorff coefficient field, the equalizer of two continuous functions is closed; a closed set containing a dense subset contains every point. Use continuity of the columns to prove continuity of the trace and determinant, and apply this to the induced topology on the actual kernel subgroup of the sign character. The resulting trace identity on all kernel elements permits an application of the verified Module 18 residual decomposition theorem. Compatibility of matrix characteristic polynomials across coefficient embeddings follows from Module 15's coefficient transport.

## Manuscript coverage and remaining obligations

* `prop:direct-residual` (1913ff.), `thm:intro-residual` (275ff.): candidate proof of the residual algebraic conclusion from the dense conjugacy saturation of a set of representatives in the kernel, under explicit continuity, invariant-complement semisimplicity and determinant/sign hypotheses. The arithmetic construction of Frobenius elements, their density in this subgroup, the actual residual representation and its semisimplification, and preservation of the geometric Frobenius polynomial through semisimplification remain open formalization obligations.
* `thm:input-CBN` (3448ff.): continuity passage is proved in the candidate code for rank two; actual arithmetic Chebotarev and the general Brauer–Nesbitt isomorphism statement are not proved. The specialized Module 18 argument avoids the need for general Brauer–Nesbitt once its hypotheses are established.
* `lem:promotion` (3065ff.): common-coefficient characteristic polynomial transport for actual matrices. The compatible-system construction, arithmetic density, and general representation isomorphism remain outstanding.
* `lem:B-det`, `lem:Euler-trace-direct`: determinant and trace input identification with the geometric representation remain outstanding.

No complete numbered manuscript statement is newly certified by this candidate alone. No previously verified source files or manuscript statements are modified. Local completion theory and the p-adic Hodge/modularity-lifting inputs remain outstanding and are not replaced with axioms in this module.

## Verification

16 theorems, 2 definitions, 18 explicit axiom audits. Source-level inspection and matching of declaration/audit names only; Lean and Lake are unavailable in this environment. The module is not kernel-verified until local direct compilation, clean axiom audits and a successful Lake build. Mathlib API reference: v4.34.0, `Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`, `Mathlib/Algebra/Polynomial/Coeff.lean`, `Mathlib/Topology/Defs/Basic.lean`.
