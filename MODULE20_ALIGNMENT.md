# Module 20 — Ordinary principal units and compact kernels

## Source and scope

Authoritative source: `Pasted text.txt`, Hilbert Modularity of Finite-Field Hypergeometric Functions for Odd Prime-Power Denominators (latest manuscript supplied for this project). SHA-256: 6a084814b89e29a1bce9ff1ebf9afa766050a0d210796c86d1b6b3adcbb7d72b. The index detects 56 labelled environments: 16 theorems, 22 lemmas, 12 propositions, 3 definitions, 3 corollaries. It is an index with this module's coverage, not a cumulative certification of all earlier modules.

## Exact mathematical contributions

* Lines 2848–2863 (`lem:local-weightzero`): `compact_open_quotient_finite` and `finite_image_open_subgroup` use actual quotient topology on a compact group. If a character kills an open normal subgroup, its image is finite. The open subgroup condition must come from local reciprocity and the rank-one de Rham classification; neither has been formalized here.
* Lines 2865–2892 (`lem:pro-p-removal`): for a commutative ring R and ideal I containing p, `principal_power_step` proves u^p−1 ∈ I^(n+1) from u−1 ∈ I^n, n>0. `principal_power_iterate` iterates this; the proof uses actual quotient rings and the square-zero binomial formula. `principalUnits`, `principalReduction`, `principalLayer` are actual subgroups and homomorphisms, not abstract congruence predicates. `congruence_quotient_pgroup` proves the actual congruence quotient is an IsPGroup; `congruence_quotient_finite` and `congruence_quotient_card` give finiteness and p-power cardinality assuming finiteness of the residue ring and, for cardinality, primality of p. `quotient_of_principal_units_pgroup` establishes the algebraic cofinal-kernel criterion, not the full pro-p topology. `removed_character_inertia` reuses Module 14 to prove trivial reduction and finite inertia image for removal of a given lift with matching reduction.
* Lines 2936–3007 (`prop:SWcheck`): these results support condition (iv) only. No Hilbert modularity existence assertion is made.

## Remaining obligations

To obtain the full local assertions, instantiate R with the ring of integers of a finite extension of Q_p, prove finiteness of its residue rings, the topology of its principal-unit filtration, compactness and closedness of the image, and identify its quotient as pro-p; construct the Teichmuller lift with the prescribed reduction. Derive open kernel for weight-zero de Rham characters using local reciprocity, then apply the compact group result. The actual lattice image and reduction in `lem:lattice-ordinary-ordering`, geometry, normalized local valuations, Chebotarev, p-adic Hodge theory, Skinner–Wiles and compatible-system promotion remain unresolved in full. The manuscript has not been changed. No statement is classified as fully formalized by this module alone.

## API checks and limitations

Consulted the public mathlib4 v4.34.0 sources: Mathlib/RingTheory/Ideal/Operations.lean, Mathlib/GroupTheory/PGroup.lean, Mathlib/GroupTheory/QuotientGroup/Defs.lean and Basic.lean, Mathlib/Topology/Algebra/Group/Quotient.lean, Mathlib/Topology/Compactness/Compact.lean, Mathlib/Algebra/Group/Units/Defs.lean. Checked API names for ideal powers, p-group quotients, quotient lifts and compact discrete spaces. Static source review only; Lean executable and the user's built project are unavailable in this runtime. Local compilation and axiom audit are mandatory. No custom axiom or admitted proof is present in the candidate source.
