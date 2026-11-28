# Module 12 — Raynaud torsion algebra

Authoritative source: the November 24, 2026 LaTeX manuscript, `Pasted text.txt`.
This module follows the toric-factor and Raynaud exact sequence discussion
(lines 2589–2665), and the rank-one dimension calculation (lines 2703–2736).

| Manuscript location | Lean declaration(s) | Scope |
|---|---|---|
| `lem:toric-factor` (2589–2616), `thm:input-poincare-toric` (3513–3517) | `toric_rank_factors` | Proves the dimension/rank saturation step from the rank additivity, dimension additivity, and rank bounds. |
| Paragraph preceding and following `eq:Raynaud` (2630–2665) | `lift_period`, `torsion_period_exists`, `lifts_differ_in_lattice`, `boundary_independent`, `boundary_additive` | Abstract additive group lift and period calculations; independence is expressed by an explicit witness in the lattice. |
| Same paragraph | `boundary_surjective`, `boundary_zero_iff_torsion_lift`, `torsion_kernel_zero`, `torsion_lift_unique` | Surjectivity, kernel and injectivity calculations for the finite-level torsion sequence, conditional on the covering group, its quotient map and lattice hypotheses. |
| Same paragraph | `period_transition`, `torsion_transition_surjective` | Multiplication compatibility and surjectivity on covering-group torsion given divisibility. |
| `lem:Y-rankone` (2703–2736) | `period_rank_one` | Arithmetic cancellation of the positive field degree from the dimension identity. |

## Interpretation

Write the multiplicative torus additively as T, with period lattice Y an additive subgroup of T and quotient group B. A surjective homomorphism q with kernel Y is supplied as a hypothesis wherever needed. The operation `n • t` models taking an nth power. The period of an n-torsion point with lift t is n • t. The relation modulo nY is expressed by the existence of a lattice element with specified n-fold multiple. The source proves the corresponding finite-level elementwise identities, rather than defining the entire sequence as morphisms of group objects.

## Remaining obligations

- Construct the actual local abelian variety, torus, lattice and uniformization, and prove the kernel/surjectivity/divisibility/torsion-free hypotheses in this setting.
- Construct the homomorphism to the actual quotient Y/nY and formalize exactness as a sequence of group homomorphisms; identify all transition maps.
- Construct inverse limits and tensor with Q_p, and prove Galois equivariance/functoriality and the Tate module identification.
- Establish the geometric toric rank inputs, semistable reduction and splitting after extension.
- Establish the field action and vector-space dimension identity in `lem:Y-rankone`.
- The earlier Hensel lifting, full cluster construction, and DDMM geometric criterion are not discharged by this module.

No custom axioms or admitted proofs are present in the source. This is a partial formalization, not a proof of the complete Raynaud exact sequence or the full manuscript lemmas. All 13 declarations have axiom audit commands. Compilation has not been performed in the authoring environment; local verification is required.
