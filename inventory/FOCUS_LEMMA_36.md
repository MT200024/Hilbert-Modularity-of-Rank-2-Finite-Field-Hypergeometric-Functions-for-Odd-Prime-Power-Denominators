# Focused lemma #36 — lem:Raynaud-descent

Source: original November 24 manuscript, lines 2667–2700 and preceding Raynaud exact sequence discussion (2645–2666). Branch starts from the #34 certificate e4d78d58492cb3dd4f85d0d70c0784a6449ab99f; preserve frozen Run 483 certificate. Relative count 17/43, 13/21 lemmas.

## Manuscript clauses
The exact Tate sequence descends to G_K; K_N algebraic endomorphisms preserve the toric subspace and act on the quotient; G_L acts trivially after enlarging the splitting field. Proof also establishes independence of the toric subspace under choice of splitting extension by passage to the composite and comparison of equal dimensions. Cyclotomic character nontriviality is justified by the unbounded cyclotomic local degrees, not assumed without a source.

## Initial development
Reuse RaynaudDescent.lean and ActualRaynaudQuotient.lean verified algebraic components. The new raynaud_descent_from_exact_period_map proves the intrinsic kernel description, ambient Galois and commuting endomorphism stability, quotient equivalence, triviality and finite quotient factorization from a supplied surjective period map and its restricted action. The difference condition is now derived from that map rather than independently assumed. This batch is an algebraic assembly, NOT a certification.

## Remaining gates
1. Reopen exact cited SGA 7 I IX (14.2.2), manuscript Raynaud input and local cyclotomic-facts lemma; identify actual local field and Galois restriction, Tate module, split torus and period lattice from geometric uniformization as typed literature inputs. Check whether the preceding inverse-limit exactness argument has verified geometric interfaces in RaynaudTorsionAlgebra.lean.
2. Derive the required nontrivial cyclotomic character on G_L using the verified unbounded cyclotomic degrees and finite extension, and identify normality and finite Galois quotient using Mathlib actual fields/groups.
3. Construct the RM ring action on the quotient from commuting algebraic endomorphisms of the actual B, with the manuscript's exact field-of-definition hypothesis. Show that induced maps preserve ring operations and the exact sequence is equivariant.
4. Apply the already verified character_subspace_independent_of_common_extension to the actual composite field, using the geometric equality of dimensions. Do not assume the descent conclusion.
5. Strict compile and audit, exact statement/literature review, then update both registers relative to cited inputs. Do not mark complete until all gates pass. Do not advance to another lemma until #36 certified. No sorry/admit/custom axioms; no merge; no changes to main or original manuscript.

First batch modifies existing imported module and workflow branch filter, so the verification run checks the new declarations.
