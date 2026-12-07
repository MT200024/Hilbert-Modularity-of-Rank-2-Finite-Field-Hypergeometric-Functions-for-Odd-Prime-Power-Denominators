# Paper I reuse for Paper II

Source: user-supplied hilbert_modularity_paper_i_public_github.zip. Paper I manuscript by Mohit Tripathi and Ankush Goswami; foundational Lean development assembled by AxiomProver. Archive BUILD_STATUS.md records Lean 4.34.0, Mathlib 5ed2965256430c3649e86755f9576b54eca72435 and 72 admitted literature inputs. ATTRIBUTION.md records publication permission but no open-source license. This integration independently adapts mathematical constructions using Mathlib and Paper II; no archive source is copied or imported.

## First bridge: #14

Paper I EulerCover/FunctionField.lean (genericCoverRing_finite, genericCoverRing_finrank, genericCoverRingEquivFunctionField, coverFunctionField_isSeparable) and RingTheory/AdjoinRoot/RootsOfUnity.lean (rootScaling). New Paper II declarations generic_euler_monic, generic_euler_degree, generic_euler_finite, generic_euler_finrank, generic_euler_geometric_field and genericDeckEquiv. Await strict replay. Generic field over algebraically closed constants does not by itself identify a base-changed affine scheme or smooth proper model.

## Remaining reuse map

- #14: EulerCover/Integrality, Smoothness, TameBranch, FiniteBranch, InfinityBranch, BaseChange, FunctionField, DeckTransformations. Compare Paper I branch-open root algebra and Paper II localized normalized equation; prove exact comparison and extend to the proper model.
- #15/#16: Geometry/GroupScheme/PlusCurveJacobian (PointedCurveJacobian), CategoryTheory/GroupObjectKernel. Adapt the pointed universal property to the actual Dickson quotient and old-denominator morphism. Existence of a Jacobian and connected norm kernel requires separate justified geometric input.
- #17/#18: EulerCover/Cohomology and CategoryTheory/Abelian/Idempotents; check coefficient action on the primitive factor and exact projectors.

## Literature policy

The user accepts documented literature inputs. Paper I ASSUMPTIONS.md entries 17, 32, 36, 37, 39, 41 are relevant candidates for proper-model extension, Euler family, cohomology, quotient and function-field comparisons. Entries 5, 7, 8, 13 concern Jacobian/Tate or real multiplication, but their precise domains and prime-specific hypotheses must be checked; none is promoted automatically to prime powers. Entry 14 is prime-plus Raynaud uniformization, not a proof for Paper II. Entry 56 concerns Skinner–Wiles; compare exact cited hypotheses.

Keep original proofs free of sorryAx and custom axioms. Express accepted, applicable external results as explicit typed hypotheses on actual objects, record exact source and discharge applicability. No new manuscript certificate from this batch until verification and clause-level correspondence pass. Preserve original LaTeX and main. Frozen count 16/43.


## December 6 follow-up (Run 47728542335)
All eight Paper I native workers (16 selected declarations) and all nine Paper II bridge workers passed independent replay and strict transitive audit at 59a315eb. This is infrastructure evidence, not 17 new certificates. The audited affine cohomology remains distinct from proper H1.
New candidate EulerAffinePowerBridge.lean at 85ae4820: actual cleared-equation and pole-localized ring maps for m | N, N=m*d, the contravariant scheme map, root and base formulas, and the normalized field-coordinate relation y=(1-x)U. Priority workflow 2fcb1c5a independently replays this and #5, #6, #19, #37, #38, #39, graph and residual bridges. The new candidate has not yet passed CI. For #14 still prove the branch-open localization equivalence, chart smoothness/ramification, proper extension and geometric H1 rank; for #15–17 and #18/#22 identify the actual old-denominator quotient morphism and projectors on proper cohomology. No source from Paper I is copied. Preserve original manuscript and main; frozen register remains 17/43 (four relative).
