# Formalization report — November 23, 2026

## Source verification (programmatic)

- Exact attached source SHA-256: `6a084814b89e29a1bce9ff1ebf9afa766050a0d210796c86d1b6b3adcbb7d72b`
- Labeled statement counts: theorems 16; lemmas 22; propositions 12; definitions 3; corollaries 3; total **56**.
- Full verbatim source statements: 56/56, grouped by section and by file.
- Machine-checked complete proofs of those manuscript statements **in this fresh repository**: **0/56 certified**.
- Partial foundational Lean source: 7 modules (parameters, cusp depth, GPRV parameter arithmetic, numerical calculations, trace polynomial, elementary quadratic field identity, Euler rational-function identity).
- Two special named proofs of the introduction's theorems are captured in the proof dossier.
- Literature restatements distinguished: 12 / 56.

## Actual execution / verification

- Local `lean` binary present: **No**.
- Local `lake` binary present: **No**.
- Mathlib downloaded in this execution environment: **No**.
- `lake build PaperIIClean` **NOT RUN** (not possible in this environment).
- Static extraction / count audit: **RUN and passed** during bundle creation.
- Prior successful Lean builds of other repositories are **not** counted as this project's build.

## Not certified and cannot yet be accepted as formal proof

- Actual GPRV effective hypergeometric sheaf, Frobenius trace, descent and normalization.
- Hyperelliptic quotient, RM decomposition, geometric irreducibility and polarizations.
- Galois representation over K_N and residual semisimplification.
- Deep-cusp cluster pictures, toric and ordinary local Galois filtration.
- Precise Skinner--Wiles theorem statement plus verification of every hypothesis.
- Automorphic compatible-system promotion, geometric Frobenius normalization and full primewise trace identity.

## High-priority mathematical checks (not claims of error)

1. Compare the exact GPRV finite-field normalization and the choice of geometric versus arithmetic Frobenius.
2. Confirm all Skinner--Wiles hypotheses including a *single global ordering* at every place over p and the residual ratio character.
3. Verify the Raynaud toric filtration descends correctly from an extension L/K to a D_v-stable one-dimensional quotient over K_N.
4. Verify the residual semisimplification is derived for the *actual* p-adic realization and is not adopted as an assumption.
5. Keep the cohomological dual determinant and nebentype conventions consistent, especially across all coefficient primes and inert Frobenius powers.

## Rule for promoting a statement to VERIFIED

A statement is VERIFIED only after a faithful typed Lean declaration with its actual quantified hypotheses and conclusion is produced, imports only independently established theorems, has no placeholders, and passes `lake build` and a dependency/axiom audit in the pinned environment. A compiled tautology or a result assuming its own conclusion is **not** a verification.
