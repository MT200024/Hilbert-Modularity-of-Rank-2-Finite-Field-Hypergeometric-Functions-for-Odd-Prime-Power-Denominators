# Module 22: Principal-unit topology

Source: latest Paper II manuscript `Pasted text.txt`, lemma `lem:pro-p-removal` (lines 2865–2892), proposition `prop:SWcheck` (line 2936 and the application at lines 2992–3004). No manuscript edits.

## Content of the candidate

- `ring_principal_power_tendsto`: use Module 20's `principal_power_iterate` and Mathlib `IsAdic.hasBasis_nhds` to establish convergence of p-power iterates in the actual adic ring topology.
- `units_principal_power_tendsto`: prove convergence both for unit values and inverse values, using the actual induced topology of Mathlib units.
- `subgroup_principal_power_tendsto`: restrict convergence to a subgroup contained in principal units.
- `discrete_image_pgroup`: a continuous surjection from such a subgroup to a discrete group has p-group codomain.
- `open_normal_quotient_pgroup`, `compact_open_quotient_card`: use actual quotient groups and quotient topology, compactness and the open-kernel property. For prime p, each open normal quotient of a compact principal-unit subgroup has order a power of p.
- `character_range_compact`, `character_range_closed`, `character_range_quotient_card`: the image subgroup of a continuous character from a compact domain is compact, is closed in a Hausdorff ring's unit group, and has finite p-power open normal quotients when its image lies in principal units.
- `continuous_teich_character`, `continuous_removed_character`: canonical lift and removal from Module 21 are continuous provided the residue units have discrete topology and the residual character is continuous.

## Exact limitations

The results concern actual Mathlib ring, group, quotient and topology structures but are general theorems with explicit hypotheses. The manuscript's local coefficient field ring of integers has not been instantiated. In particular, the appropriate adic topology, residue reduction continuity, compactness of the specific decomposition group, total disconnectedness/profinite structure of the image, and the identification of the image with the topological quotient of that group remain to be supplied. Module 21 establishes the algebraic lift and finite inertia image under its stated hypotheses; this module supplies the finite-quotient condition, not a full formalization of `lem:pro-p-removal` or `prop:SWcheck`. No Skinner–Wiles theorem is asserted or assumed as a new axiom.

## Verification

11 theorem declarations, each with `#print axioms`; no public definitions added. Static inspection only. Lean and Lake were not installed in the current working container, so the file is an uncompiled candidate. Check on Lean 4.34.0 using the user's existing project. No previous module files are overwritten by this archive. The TSV is a 56-entry manuscript index showing this module's coverage only, not a cumulative proof certificate.

## API references

- Mathlib v4.34.0 `Mathlib/Topology/Algebra/Nonarchimedean/AdicTopology.lean`
- Mathlib v4.34.0 `Mathlib/Topology/Algebra/Constructions.lean`
- Mathlib v4.34.0 `Mathlib/Topology/Algebra/Group/Units.lean`
- Mathlib v4.34.0 `Mathlib/Topology/Algebra/Group/Quotient.lean`
- Mathlib v4.34.0 `Mathlib/GroupTheory/PGroup.lean`
