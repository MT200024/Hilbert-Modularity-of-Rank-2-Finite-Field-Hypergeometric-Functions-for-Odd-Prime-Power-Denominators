# Module 18 — Residual semisimple descent

Source: Paper II, authoritative manuscript 2026-11-24 (`Pasted text.txt`).

## Mathematical contribution

For actual linear endomorphisms of k × k with a multiplicative group action, prove a common nonzero fixed vector on a subgroup H when every element has trace 2 and determinant 1. Write each matrix as I+[[u,b],[c,-u]]. Then u²+bc=0, and the trace of a product gives 2uv+bf+ce=0. If b≠0, (b,-u) is fixed by every member, by the identities (vb-eu)²=0 and b(fb+vu)=0. The c≠0 chart is symmetric; when all off-diagonal entries vanish the operators are identities. Trace two and a shared fixed vector imply that every displacement is a scalar multiple of that vector. Normality makes the fixed submodule stable under the ambient group. Semisimplicity (expressed by invariant complements) forces the subgroup to act trivially. Module 15 then supplies the explicit equivariant linear equivalence with 1 ⊕ δ when δ is a nontrivial sign character and the determinant equals δ.

## Status

* `prop:direct-residual`: the abstract rank-two algebraic descent is supplied, conditional on trace and determinant for **every** element of the sign kernel, the invariant-complement formulation of semisimplicity, and a negative coset representative. Not a certification of the full geometric proposition.
* `thm:intro-residual`: the same algebraic component. Actual specialization, descent twists and geometric Galois realizations still need integration.
* `thm:input-CBN`: not formalized. The rank-two argument provides an alternative to invoking the general Brauer–Nesbitt theorem for the trivial restriction once the characteristic-polynomial equality holds everywhere. Chebotarev and continuity are still needed to extend Frobenius data. Identification of coordinate trace/determinant with actual Frobenius characteristic polynomial coefficients, and construction of the actual semisimplification, are separate obligations.
* `lem:ratio-field`, `lem:B-det`: sign and determinant are inputs to this module, not conclusions of it.

## Verification

17 theorems, 3 definitions, 20 explicit axiom audits. Static source check and symbolic verification of the key polynomial identities completed. Lean and Lake are not installed in the creation environment. The new file is not kernel-verified until direct compilation, clean axiom audits and a Lake build succeed locally. No existing files or manuscript text are modified. No full numbered manuscript statement is newly certified by this module alone.
