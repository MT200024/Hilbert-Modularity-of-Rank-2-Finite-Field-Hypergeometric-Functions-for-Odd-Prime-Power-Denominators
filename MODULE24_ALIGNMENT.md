# Module 24 — Cyclotomic root valuations

Source: authoritative Paper II manuscript uploaded 24 November 2026, `Pasted text.txt`.

Status: candidate, not locally compiled. Modules 1–23 have clean user-reported audits; 380 tracked declarations. Module 24 adds 22 candidate theorems, no new public definitions.

## Alignment

- `lem:cyclotomic-local-facts` (line 375), `eq:root-unity-valuation`: use primitive root power relations, multiplicative valuation properties and evaluation at 1 of the prime-power cyclotomic polynomial. Derive the exact normalized order for any primitive root of order p^(s+1) in an ambient cyclotomic number field and its actual adic completion. Does not assume a comparison between two completions.
- `lem:center-bounds` (line 2077), `eq:center-distance`: derive the positive offset bound and separation bound for nontrivial p-power roots and distinct noninverse pairs; reuse the algebraic identities in Module 9. Explicit roots and noncoincidence hypotheses still need to be connected to the manuscript's integer index range and both signed centre definitions. No claim of full lemma verification.
- `lem:quadratic-coeff` and `lem:ternary-centers`: supporting valuation input only.

## Remaining dependencies

The identification of the rational normalized order with the specified extension of the rational p-adic valuation, the real cyclotomic completion degree, the full indexed/signed centre statement, and actual Hensel lifting remain. The normalization is used only on nonzero field elements; its auxiliary definition has a junk value at zero. No new hypothesis on the manuscript theorem is asserted: the nonzero prime-log condition in general lemmas is discharged for the actual prime using Module 23. No custom axioms or admitted proofs are deliberately introduced.

## Mathlib APIs consulted

Mathlib v4.34.0: RingTheory/Polynomial/Cyclotomic/{Basic,Eval,Roots}.lean; RingTheory/RootsOfUnity/PrimitiveRoots.lean; RingTheory/Valuation/Basic.lean; Algebra/GroupWithZero/WithZero.lean. The primitive-order divisor lemma uses a fallback proof search because the exact name may differ by version. Local elaboration must be checked.

## Audit

All 22 public theorems have individual `#print axioms` commands. Static checks do not certify compilation. No earlier module is replaced by this archive.
