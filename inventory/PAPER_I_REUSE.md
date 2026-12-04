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

## Coordinated five-priority candidate deployment

Independently formulated mathematical adaptations from the inspected archive, with original AxiomProver attribution retained here. Lean 4.34 and pinned Mathlib unchanged; no wholesale source import.

- #14: PaperIReuseEuler.lean constructs the monic rescaled Euler equation with Y=(1-x)U, proves the simple zero and Eisenstein property, proposes integrality of the rescaled root ring over any constant field and nonzero tame derivative. Remaining: ring isomorphism of denominator opens, base change, full normalized smooth proper cover, ramification indices and cohomological ranks.
- #15: PaperIReuseQuotient.lean constructs the actual generic stalk pullback, and uses the existing degree-two fixed-field proof to identify the image of a specified quotient map after proving its coordinate images and invariance. Remaining: construct the morphism and its actual function-field coordinates, check field algebra compatibility and invariance; do not count this conditional lemma as completion.
- #15/#16: PaperIReuseJacobian.lean states the pointed Jacobian universal property on the actual glued Dickson curve, proves the old-denominator map over the base and preserves the distinguished point, and derives the unique Jacobian map from supplied pointed Jacobians. Remaining: justified existence/representability for these curves, geometric connectedness, Picard norm identification. Compare Paper I PointedCurveJacobian and Stacks/Mordell integration.
- #16: PaperIReuseNormFibre.lean constructs the actual scheme-theoretic norm fibre of a supplied morphism of commutative group schemes, with its universal property. Remaining: connected identity component, prove abelian variety and primitive factor identification.
- #17: restrict compatible commuting endomorphisms to the actual norm fibre and prove composition. Remaining: actual symmetric deck correspondence, descent, addition and rational endomorphism algebra, stability of connected component, field embedding and rank. Do not assert RM exists from this restriction lemma.

All declarations are candidates pending full build and strict axiom replay. Accepted published inputs remain explicit typed hypotheses after exact source/prime-power review; do not import admitted conclusions as proved. No new statement certificate. 16/43 frozen. No manuscript or main changes.
