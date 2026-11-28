# Module 27 — Dickson coefficient valuations

Source: authoritative Paper II manuscript uploaded Nov 24, 2026 (`Pasted text.txt`), SHA256 `6a084814b89e29a1bce9ff1ebf9afa766050a0d210796c86d1b6b3adcbb7d72b`.

## Mathematical scope

- `lem:quadratic-coeff` (line 2123), `eq:H-valuation`: derives the opposite offset multiplicative value 1, derives the square-minus-four normalized order, and proves the coefficient order 2a - 2v(1-z^j) for both signs. Uses actual polynomial and derivative proofs in Module26 and actual valuation results in Modules23–25. The final statements quantify over arbitrary factors with the exact polynomial identity, not just an existential witness. The factor uniqueness argument compares second derivatives.
- `lem:ternary-centers` (line 2378): supplies its coefficient formula at p=3; Module25 supplies the indexed distance bounds and unique exceptional centre.
- `prop:twin-splitting-zero` (line 2170): establishes the derivative N^2 at -2 for odd N, and N^2 at 2, by induction on the actual polynomial recurrence. Does not construct G_± or the simultaneous factorizations.

## Precise assumptions and unresolved links

K is a field of characteristic zero for the coefficient results, w is an actual Mathlib valuation K → WithZero (Multiplicative ℤ), p is an odd prime, and log(w(p)) is nonzero. These hypotheses express the normalization of the local discrete valuation in this portion of the manuscript; they are not asserted for arbitrary valuations. The rational normalization is used on nonzero arguments in the coefficient formulas. The half-range is 0 < j, 2j < p^a. Oddness is explicitly supplied, and follows from the manuscript's assumption that p is odd. No new assumptions on the manuscript's parameters are proposed. The comparison with the specified extension of the rational p-adic valuation and full real completion degree remain unresolved. Simultaneous polynomial factorization, actual Hensel lifting, cluster theory, and geometric/automorphic arguments remain unresolved. This is a partial alignment report, not a certificate of the whole manuscript.

## Verification status

Candidate source; Lean is not installed in the preparation environment. Static checks only, with exactly 22 theorem declarations and 22 matching #print axioms commands. Local Lean 4.34.0 compilation and warning cleanup are required. No previous files overwritten by the ZIP. No AXLE used.
