# Module 28 — Dickson cusp factorization

Source: user re-uploaded authoritative Paper II manuscript, `Pasted text(20261127-055550).txt`, SHA256 `6a084814b89e29a1bce9ff1ebf9afa766050a0d210796c86d1b6b3adcbb7d72b`. Byte-identical to the earlier `Pasted text.txt` in the preparation environment.

## Scope

The two exact equations `eq:Dplus-factor` and `eq:Dminus-factor` (lines 2070–2075) are the targets. The candidate uses the actual scalar extension of the integer Dickson polynomial (Module 26). It proves monicity and degree by induction on its recurrence, removes double factors one at a time while retaining roots and vanishing derivatives at distinct centres, and uses monicity and degree to obtain equality. The range `Finset.range (N/2)` is zero-based, with manuscript index j=i+1; for odd N this is precisely the intended half-range. The endpoint squares follow from formal differentiation and Module 27's derivative formulas. These results support `prop:twin-splitting-zero` and `prop:ternary-twins` but do not assert their full conclusions.

## Dependencies and remaining obligations

Uses Module 25 centre distinctness, Module 26 individual double factors and Module 27 endpoint derivatives. Field characteristic zero, odd N and a primitive N-th root are used in the two specialization theorems. No new mathematical assumption on the manuscript parameters is intended. The full product formula is proved, not a hypothesis. Removing one centre from the full product, integral coefficient rescaling in the local valuation ring, finite extensions containing beta, Hensel existence/uniqueness, actual root enumeration, and cluster geometry remain outstanding. The degree and root arguments do not prove the discriminant or the geometric quotient construction.

## Verification status

Candidate only. Lean/Lake unavailable in the preparation container. Public Mathlib documentation consulted; the exact v4.34.0 source could not be retrieved in this session. Static source and package checks are not Lean compilation. No AXLE used. No existing Lean source overwritten by this ZIP. 18 theorems, 1 definition, 19 axiom audit commands.
