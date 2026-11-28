# Module 17: Cyclotomic quadratic character

Source: authoritative Paper II LaTeX manuscript of November 24, 2026 (`Pasted text.txt`).

## Status
Candidate Lean source. Static review only; the Lean 4.34.0 executable is not available in the preparation environment. The local direct compilation, linter output, and all 26 axiom reports must be checked before accepting this module.

## Manuscript alignment
- `lem:cyclotomic-local-facts` (line 375): `real_relative_degree`, `real_absolute_degree`, `real_prime_power_degree` establish the global degrees using the actual intermediate field and Galois correspondence. They do not identify the completion or prove its degree. Module 16 supplies the full-field ramification and reduction results.
- `lem:ratio-field` (line 2019): Module 15 establishes the global generation identity; this module adds the actual relative Galois group of order two, constructs a sign character, proves its action on the primitive pth root, and supplies normal-extension restriction and kernel results. Identification with the residual cyclotomic character and the absolute local decomposition group is not asserted.
- `prop:direct-residual` (line 1913): the character constructed here is a genuine homomorphism on the finite relative Galois group. The actual residual semisimplification and Frobenius comparison are separate obligations.
- `prop:SWcheck` (line 2936): the global ratio character has the required algebraic sign behavior; the comparison with actual residual Galois representations and local decomposition groups is outstanding. No Skinner–Wiles conclusion is assumed or asserted.

## Mathematical dependencies
Reuses Module 4 inversion and fixed-field proofs, Module 15 primitive-root and sign lemmas, Module 16 prime-power degree. Public Mathlib v4.34.0 APIs consulted: `FieldTheory/Galois/Basic.lean`, `GroupTheory/OrderOfElement.lean`, `FieldTheory/Normal/Basic.lean`. In particular, the finite Galois correspondence, tower law, cyclic subgroup equivalence and surjectivity of restriction are genuine imported theorems. The normal-overfield lemmas explicitly assume a normal tower, not the desired character conclusion.

## Remaining obligations
No full manuscript lemma is newly certified here; the global degree and finite-group components are strengthened. The absolute local decomposition comparison, normalized local valuations, Hodge–Tate theory, geometry and automorphy remain. An axiom-clean proof of an auxiliary theorem is not a proof of the full manuscript statement.
