# Module 11 — Twin separation and cluster parity

Source: the November 24, 2026 Paper II LaTeX manuscript, `Pasted text.txt`, specifically Definition `def:input-clusters` (lines 844–856), Lemma `lem:pair-cluster-parity` (2254–2277), Theorem `thm:deep-toric` (2279–2356), Proposition `prop:ternary-twins` (2446–2554), and Theorem `thm:ternary-toric` (2556–2577). Line numbers refer to the supplied manuscript; labels are the primary anchors.

## Declaration alignment

| Lean declaration | Manuscript content represented |
|---|---|
| `strict_perturbation` | Equality of distance valuations when one displacement is deeper than the distance. |
| `two_perturbations` | Cross-block valuation equals the centre-distance valuation after both roots are displaced. |
| `separated_discs` | Disjointness of discs strictly deeper than the distance between centres. |
| `shallow_disc_contains_twin` | A shallow disc meeting a deeper twin contains its other root. |
| `deep_cluster_one_block` | A deep cluster lies in a single block, under the stated cross-block and depth hypotheses. |
| `maximal_child_contains_twin` | A maximal child meeting a nested proper twin contains that twin. Clusterhood, nesting, properness, and maximality are inputs. |
| `blockUnion`, `separatedBlocks` | Finite union and recursive disjointness of a list of blocks. |
| `twin_union_card` | A disjoint union of whole twins has exactly twice the number of blocks as its cardinality. |
| `odd_child_meets_exception` | A shallow child of odd cardinality must meet the exceptional singleton set, given its disjoint block decomposition. |
| `card_le_two_of_no_three` | Finite cardinality bound used in the disjoint-children argument. |
| `odd_family_card_le_two` | Disjoint sets meeting a set of at most two roots number at most two. |
| `deep_odd_children_bound` | At most two odd children when a parent has at most two roots. |
| `shallow_odd_children_bound` | At most two odd children when each child has the indicated disjoint decomposition into whole twins and exceptional singletons. |

## Remaining obligations

The abstract distance function takes values in a linearly ordered type (for instance extended valuation depths); symmetry and the ultrametric inequality are hypotheses. The module does not instantiate them for the actual p-adic field or establish the valuation of a zero difference. The finite-child arguments use explicit hypotheses on pairwise disjointness, containment, and block decomposition. They do not yet construct the actual cluster family from the manuscript's roots, prove all the nesting and decomposition hypotheses from that construction, or prove that the lifted roots exhaust the Dickson polynomial. Thus this is partial formalization of `lem:pair-cluster-parity`, not a certified full formalization of that lemma. Actual Hensel lifting, root construction, the DDMM geometric criterion and its application to the Jacobian and primitive factor remain outstanding. No custom axioms or admitted proofs are introduced.

## Verification

12 theorems, 2 definitions, 12 axiom audit commands. Static source and archive checks only. A Lean executable is not installed in the preparation environment; local compilation and Lake build are required. Use Lean 4.34.0 and the existing project dependencies. No manuscript changes or changes to prior modules are made.
