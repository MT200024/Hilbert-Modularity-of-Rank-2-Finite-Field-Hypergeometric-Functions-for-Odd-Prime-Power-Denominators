# Module 14 — Local ordinary algebra

Source: the authoritative November 24, 2026 LaTeX manuscript (`Pasted text.txt`), *Hilbert Modularity of Finite-Field Hypergeometric Functions for Odd Prime-Power Denominators*. The line numbers below refer to that source. No source changes are made.

## Scope and statement-level status

All entries below are **partial**, not certifications of the complete manuscript statements. The new Lean results concern the algebraic subarguments with explicit hypotheses. The main arithmetic-geometric objects and comparison theorems are not constructed here.

| Manuscript label | Source lines | Lean contribution | Remaining work |
|---|---|---|---|
| `def:DO` | 678–707 | `rank_one_section`, `rank_one_surjective`, `rank_one_kernel_component`, `rank_one_decomposition`, `rank_one_coordinate_unique`, `rank_one_intersection_zero`, `ordinary_kernel_stable`, `quotient_character_value`, `field_quotient_section`, `field_quotient_surjective` | Construct the actual labelled Tate module and stable quotient; define labelled Hodge–Tate weights and prove the required weight-zero property. The abstract quotient is not a definition of DO itself. |
| `lem:Raynaud-descent` | 2667–2701 | `splitting_eigenspace_independent` uses the already checked Module 13 kernel/eigenspace theorem for two choices of subgroup; `finite_image_from_finite_quotient` reuses Module 13 | Actual geometric subspace, independence when starting with distinct geometric quotient maps, splitting fields, nontrivial cyclotomic character. |
| `lem:Y-rankone` | 2703–2736 | `period_dimension_one` reuses the Module 12 dimension cancellation | Actual field action, faithfulness, tower dimension identity and labelled scalar extension. |
| `lem:Y-HT0` | 2738–2756 | `finite_image_from_finite_quotient`, `finite_image_restriction` | Actual finite Galois quotient and filtered de Rham descent. |
| `prop:DO`, `cor:deep-DO` | 2758–2799 | Split-quotient algebra and weight-zero dual/twist arithmetic | Actual toric reduction, equivariance, exact scalar extension, weight comparison. |
| `lem:local-weightzero` | 2848–2863 | Finite quotient and restriction arguments | Derive open kernel from local reciprocity and the Hodge–Tate weights; compactness/finite index for the actual unit group. No claim that de Rham alone is formalized. |
| `lem:pro-p-removal` | 2865–2892 | `removeCharacter` is a group homomorphism; `removal_reduces_to_one`, `removal_recovers`, `removal_finite_image`, `principal_unit_iff`, `principal_unit_product`, `principal_unit_linearization`, `ideal_principal_unit_linearization` | Construct Teichmüller lifts, identify all ideal filtration quotients, establish p-power order and the pro-p topology, closed image and continuity. The finite-image calculation is applicable to restricted inertia characters, given finite images. |
| `lem:lattice-ordinary-ordering` | 2894–2934 | `reduced_section`, `reduced_quotient_surjective`, `reduce_quotient_equations`, `residual_quotient_ordering`, `residual_ordering_unique`, `reduced_functional_nonzero`, `integral_residual_ordering` | Show the actual image lattice is free rank one and splits, establish reduced triangular coordinates from the residual composition series. The integral triangular hypothesis is stronger than the general hypothesis of the manuscript, so the integral coordinate theorem is not its replacement. The residual ordering theorem itself can be applied once the reduced triangular coordinates and nonzero functional are obtained. |
| `prop:SWcheck` | 2936–3007 | Character selection and lift removal; quotient and kernel identities | Assemble actual Galois, lattice, determinant, residual ratio, local field and pro-p data; check all Skinner–Wiles hypotheses. |
| `cor:V-auto` | 3009–3026 | `covariant_weight_pair`, `ordinary_kernel_weight`, `hilbert_weight_two`, `parallel_weight_two`; `dual_zero_weight`, `finite_twist_weight_arithmetic` for preceding remark | Actual Hodge–Tate and automorphic comparison and modularity lifting. Weight arithmetic does not prove the existence of a Hilbert modular form. |

## Reuse and verification

The module imports `PaperIIClean.RaynaudDescent` and `PaperIIClean.RaynaudTorsionAlgebra`. It uses Module13.kernel_eq_characterSubspace, Module13.finite_image_of_finite_quotient, and Module12.period_rank_one. The latter two new wrappers are counted as declarations, not new independent mathematical discoveries.

No explicit admitted proof or custom axiom declaration is in the new source. The 35 `#print axioms` commands cover all 34 theorems and the one definition. The code has been statically inspected, not compiled here: Lean is unavailable in this environment. Only a clean local compilation, axiom report, and Lake build can certify it. The module adds no unproved external facts as global axioms. Explicit local hypotheses are not necessarily established for the manuscript objects.

The manuscript has 56 theorem/lemma/proposition/definition/corollary environments (16 theorems, 22 lemmas, 12 propositions, 3 definitions, 3 corollaries); this count includes quoted external results. It is not the number of Lean declarations. The companion tracker is a source index with this module's coverage only. It does not certify earlier modules' statement-level alignment or claim any complete statement has been formalized.
