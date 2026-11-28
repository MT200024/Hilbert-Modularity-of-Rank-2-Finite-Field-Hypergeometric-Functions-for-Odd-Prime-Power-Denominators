# Module 6A alignment (candidate, awaiting local Lean verification)

Authoritative manuscript: `Pasted text.txt`, uploaded 2026-11-24, SHA256 `6a084814b89e29a1bce9ff1ebf9afa766050a0d210796c86d1b6b3adcbb7d72b`.

| Manuscript label / lines | Lean declaration(s) | Scope |
|---|---|---|
| `eq:Dickson-def`, 1139–1145 | `dickson`, `dickson_zero`, `dickson_one`, `dickson_recurrence`, `power_sum_recurrence`, `dickson_eval_power_sum`, `dickson_eval_power_inv` | Integer polynomial definition and evaluation identity |
| `rem:elliptic-three`, 1257–1264 | `dickson_two`, `dickson_three` | Low-degree polynomial computations only |
| `prop:Dickson-quotient`, 1148–1236 | `quotient_dickson_equation`, `euler_to_dickson_equation`, `dickson_eval_two` | Algebraic equation and evaluation at 2; full fixed field, separability/discriminant, genus, Jacobian factor pending |
| `prop:euler`, 1084–1135 | `deck_preserves_euler` | Scalar coordinate substitution; full cyclic cover, ramification and eigenspaces pending |
| `prop:RM-algebraic`, 1337–1407 | `inversion_deck_conjugation`, `inversion_deck_coordinates`, `symmetric_operator_commutes` | Coordinate and ring identities only; geometric automorphism construction and real multiplication pending |
| `eq:Dplus-factor`, `eq:Dminus-factor`, 2063–2075 | `dickson_plus_two`, `dickson_minus_two` | Evaluation identity only; root multiplicity and factorization pending |

The odd exponent is represented by `2*k+1` as in the verified Module 5. Evaluations of integer polynomials in K use `Polynomial.eval₂ (Int.castRingHom K)`. Field calculations can hold more generally than the manuscript's characteristic-zero setting. No manuscript hypotheses are to be removed on that basis.

No manuscript statement is counted as completely formalized merely because its algebraic component compiles.
