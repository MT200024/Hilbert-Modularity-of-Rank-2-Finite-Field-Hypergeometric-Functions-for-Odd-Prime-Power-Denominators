# Module 32 — Cusp valued completion

Authoritative manuscript: `Pasted text(20261127-055550).txt` (SHA256 `6a084814b89e29a1bce9ff1ebf9afa766050a0d210796c86d1b6b3adcbb7d72b`). Module 31 final log: 55 clean audits, 8950 jobs, exit 0.

## Construction and manuscript alignment

The candidate uses a number field containing the primitive root and rational parameter, the actual Module 31 scale splitting field, a height-one prime above p, and the Mathlib adic completion at that prime. It constructs the common field in which the scale equations are transported, proves the maximal-ideal powers are valuation balls, proves the resulting topology is adic, and obtains adic completeness from the actual completion. The rational order is compared with padicValRat via the integer prime membership and prime-power factorization. The final theorems completed_cusp_family, completed_deep_cusp and completed_ternary_twins apply the already verified Module 31 results to this field.

The p>=5 cusp-zero proposition (manuscript lines 2170–2253) and both ternary branches (2447–2556) are the main targets. The rational parameter x means xi at zero and 1-xi at one. No scale-existence or adic-completeness assumption is present in the final candidate theorem statements.

## Remaining obligations

This construction does not yet establish that the chosen prime-adic completion is a finite extension of the manuscript's specified local cyclotomic field, with its prescribed embedding. This is a genuine formalization obligation, not an assumed theorem or admitted proof. The source also requires local Lean compilation, and no new original manuscript statement is certified fully formalized by this candidate alone. The full cluster picture and geometric reduction criterion remain outstanding.

## Verification

26 theorem declarations, 6 other named declarations (including an instance and abbreviations), 32 explicit axiom audit commands. Static checks only. No Lean executable available. Public Mathlib documentation was inspected; exact pinned Lean 4.34.0 project API was not independently compiled. API and instance elaboration corrections may be necessary. No prior modules are changed. AXLE remains deferred.
