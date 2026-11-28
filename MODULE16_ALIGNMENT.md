# Module 16: Cyclotomic ramification and reduction of roots of unity

Source: the authoritative manuscript of 2026-11-24, `Pasted text.txt`, *Hilbert Modularity of Finite-Field Hypergeometric Functions for Odd Prime-Power Denominators*. We use b = a−1. Module 15 was compiled successfully in the user's project; this module does not overwrite earlier modules.

| Manuscript label | Source lines | Contribution | Still required |
|---|---|---|---|
| `lem:cyclotomic-local-facts`, `eq:degree-Kv` | 367–414 | `unique_prime_above`, `ramification_index`, `residue_degree`, `cyclotomic_degree`, `total_ramification`, `cyclotomic_prime_isPrime`, `cyclotomic_prime_liesOver`, `cyclotomic_prime_norm`, `prime_ideal_factorization`, `prime_above_eq_generator`, `ramification_at_prime`, `residue_degree_at_prime`: actual ideals of rings of integers, actual field dimension and actual ramification indices. These are applications of existing Mathlib theorems. `unramified_away_from_order`, `residue_degree_away_from_order` handle primes away from the cyclotomic order. | Real subfield's local degree, completion comparison and its total ramification. |
| `lem:cyclotomic-local-facts` | 375–414 | `reduction_detects_identity`, `reduction_preserves_order`, `reduction_order_divides_card`, `reduction_at_p`: prove reduction facts for an arbitrary ring homomorphism from a domain into a field; can be applied to residue quotient maps. | Instantiate at the actual residue field of each chosen prime, including its characteristic and cardinality. |
| `eq:root-unity-valuation`, `lem:center-bounds` | 383–406, 2077–2119 | `cyclotomic_element_norm`, `cyclotomic_prime_norm`, `prime_ideal_factorization`, `normalized_uniformizer_value`, `root_unity_value_from_index`: actual integral norm and ideal factorization plus normalized valuation arithmetic. | Identify the additive local valuation with the normalized valuation of the prime ideal; apply to roots of all lower orders and connect to centre bounds. The arithmetic lemma assumes e*v=1 and does not itself establish the valuation formula. |
| `lem:ratio-field` | 2019–2035 | `cyclotomic_prime_fixed`: actual equality of the ideal with its image under any integral automorphism; together with `prime_above_eq_generator` this gives the prime-stabilization step for the full cyclotomic field. The global field identity was compiled in Module 15. | Identification of finite decomposition groups with restrictions of absolute local Galois groups, the real subfield, and actual residual cyclotomic character. No claim that the entire lemma is formalized yet. |
| `prop:direct-residual` | 1913–1994 | Reduction at p and order preservation away from p justify the abstract reduction calculations in Modules 7 and 15, once the coefficient-ring reduction map is instantiated. | Actual Galois representation and Frobenius comparison. |

## Dependencies and verification

The module imports `PaperIIClean.ResidualDescentAndPairing`, `Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal` and `Mathlib.Tactic`. The Mathlib API was checked against the public v4.34.0 source, notably:
- https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.lean
- https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean
- https://github.com/leanprover-community/mathlib4/blob/v4.34.0/Mathlib/RingTheory/RootsOfUnity/CyclotomicUnits.lean

The 22 theorem declarations have matching `#print axioms` commands. No explicit admitted proofs or custom axiom declarations are present. Lean and Lake are not installed in the preparation environment. The local Lean 4.34.0 build and axiom audit remain necessary; the user's exact Mathlib revision may differ from the public release. The source is a candidate, not yet kernel-checked. Reuse of existing library theorems is distinguished from new proofs, and conditional valuation arithmetic is explicitly distinguished from a formalized local valuation theorem.

No manuscript statement is newly marked fully formalized on the basis of this uncompiled module. No changes to the manuscript are proposed.
