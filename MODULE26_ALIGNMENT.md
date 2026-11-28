# Module 26 — Dickson quadratic coefficient

Source: authoritative Paper II LaTeX manuscript (`Pasted text.txt`, uploaded November 24, 2026), lines 2060–2169 and 2378–2418. Depends on Modules 6A, 9, 25.

- `D` maps the actual Module 6A integer polynomial to a field. `D_eval` identifies its evaluation with the existing power-sum identity.
- `first_identity`, `second_identity` prove the derivative formulas by the recurrence and field cancellation (not assuming differentiation of Laurent functions).
- `critical_first`, `critical_second` establish derivative vanishing and the cleared second derivative at u^N=±1, u²≠1.
- `double_factor`, `critical_factor` construct a polynomial factor, rather than assume it exists. `double_factor_second`, `critical_coefficient` prove the coefficient identity for any such factor.
- `positive_centre_factor`, `negative_centre_factor` specialize to actual Module 25 indexed centres. Characteristic zero is needed to cancel 2 in the coefficient identity; it is intrinsic to the manuscript's local fields. Odd N is used at the negative centre.

## Unclosed obligations
This is the algebraic portion of `lem:quadratic-coeff`, not its complete valuation assertion. Prove that the opposite offset is a unit, normalize the valuation of N², and apply the coefficient identity. The simultaneous factorization of all roots including the exceptional simple root and the Hensel lifting argument remain separate. The local completion degree and advanced geometric/automorphic inputs are not addressed. The 56-entry index describes this module's contribution only, not a cumulative certification.

## Verification status
Candidate code, not compiled in the assistant environment (Lean unavailable). Consulted public Mathlib derivative/evaluation/divisibility API documentation, not a live pinned Lean toolchain. No previous module or manuscript is changed. 19 theorems, one definition, 20 audit commands. Local compilation and clean audit required.
