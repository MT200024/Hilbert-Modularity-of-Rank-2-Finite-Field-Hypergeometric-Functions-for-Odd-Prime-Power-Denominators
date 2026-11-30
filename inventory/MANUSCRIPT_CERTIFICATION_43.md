# Manuscript-level certification: 43/43 target

## Scope and baseline

Authoritative source: November 24, 2026 LaTeX manuscript, Pasted text.txt, file_00000000c908822f96b7172b66e7e522, 4634 lines, 188853 bytes. Preserve its statements, existing Lean theorem statements and main. This tracker supplements [MANUSCRIPT_FIDELITY_REGISTER.md](MANUSCRIPT_FIDELITY_REGISTER.md); it is not itself a proof certificate.

Target: 43 internal manuscript statements (including definitions), relative to the 13 explicitly tracked cited inputs. All 43 have supporting development or review. One historical complete certificate is recorded for lem:pair-cluster-parity at successful Run 151; 42 remain open. This is not a certificate for the present branch head. Last successful full audit recorded in the register: Run 162 (2135 declarations, zero rejected). Runs 190–192 failed with unavailable diagnostic logs at last inspection. Do not promote any new certificate until the required evidence is available.

## Acceptance criteria (each internal label)

1. Freeze the manuscript label, exact statement, and relevant unnumbered arguments; map every hypothesis, conclusion and object to Lean, with explicit equivalences where needed.
2. Use verified Mathlib results when available. For a cited published/arXiv result not formalized, record the exact source, theorem number or location, precise statement and required hypotheses. Express the result as an explicit, typed hypothesis on the relevant mathematical objects, not a custom axiom or an arbitrary proposition. Verify every application and all of its hypotheses. No original conclusion may be assumed.
3. Prove all original mathematical deductions and constructions, including necessary dependency closure; do not treat an abstract algebraic component or a successful compilation alone as a complete statement.
4. Record the Lean declaration, source path, commit SHA, full correspondence review, list of external hypotheses (including transitive dependencies), and successful build and strict axiom/regression audit for that revision. No sorry, admit, sorryAx or custom axioms. Definitions require faithful construction and verification of the relevant properties rather than an artificial theorem proof.
5. Mark certified only after all the above are satisfied. Historical certifications must be checked again at the final revision. Final main theorems must explicitly depend only on original proved deductions and justified literature inputs. Keep PR #2 draft and unmerged unless the user approves merging.

## Internal statement checklist

### A. Local cyclotomic arithmetic

- [ ] #3, line 375, lemma, `lem:cyclotomic-local-facts` — Close all normalized valuation, residue and ramification clauses on the manuscript fields.
- [ ] #25, line 2019, lemma, `lem:ratio-field` — Identify the ratio character on the actual global and local Galois groups.
- [ ] #26, line 2077, lemma, `lem:center-bounds` — Transport both centre identities and inequalities to the normalized closure valuation.
- [ ] #27, line 2123, lemma, `lem:quadratic-coeff` — Transport the complementary Dickson factor valuation; check signs and normalization.
- [ ] #31, line 2378, lemma, `lem:ternary-centers` — Verify the assembled ternary statement and the same valuation transport.

### B. Cusp splitting and cluster theory

- [ ] #9, line 844, definition, `def:input-clusters` — Identify actual root sets, clusters, additive depths and maximal proper subclusters.
- [ ] #28, line 2170, proposition, `prop:twin-splitting-zero` — Prove complete root family, exact twin and endpoint depths, exhaustion and separation in the specified closure.
- [x] #29, line 2254, lemma, `lem:pair-cluster-parity` — Recheck the existing partition certificate at the final revision. Historical certificate: Run 151; current-head recertification pending.
- [ ] #32, line 2447, proposition, `prop:ternary-twins` — Assemble the ternary splitting result, exceptional centre and all separation clauses.
- [ ] #56, line 3608, proposition, `prop:terminal-strict-audit` — Check every terminal arithmetic clause, not only the depth inequalities.

### C. Motive geometry, normalization and residual comparison

- [ ] #4, line 534, lemma, `lem:GPRV-applicability` — Match GPRV curve, datum, generic irreducibility and Galois stabilizer; verify cited hypotheses.
- [ ] #5, line 607, proposition, `prop:normalization` — Identify finite-field sums and normalizations, including generator changes.
- [ ] #8, line 807, lemma, `lem:GPRV-frob-convention` — Identify arithmetic/geometric Frobenius actions and the cited trace convention.
- [ ] #14, line 1084, proposition, `prop:euler` — Identify normalized Euler curve, deck action, ramification and cohomology rank.
- [ ] #15, line 1148, proposition, `prop:Dickson-quotient` — Identify quotient curve, genus and Jacobian factor from actual geometry.
- [ ] #16, line 1312, definition, `def:B` — Construct the specified primitive Jacobian factor up to isogeny.
- [ ] #17, line 1337, proposition, `prop:RM-algebraic` — Establish real multiplication on that factor, with the stated field action and descent.
- [ ] #18, line 1439, lemma, `lem:labelled-graph` — Instantiate the equivariant graph comparison on the actual cohomology and projectors.
- [ ] #19, line 1509, lemma, `lem:B-irreducible` — Prove absolute irreducibility of the labelled factor using cited rank-one results and checked hypotheses.
- [ ] #20, line 1554, lemma, `lem:Euler-trace-direct` — Establish the fixed-point sums, character orthogonality and Gauss/Jacobi identities for the actual curves.
- [ ] #21, line 1686, lemma, `lem:odd-N-correction` — Complete odd-denominator correction and actual character triviality.
- [ ] #22, line 1708, proposition, `prop:B-GPRV` — Establish the precise GPRV comparison, compatible-system identification and twist.
- [ ] #23, line 1847, lemma, `lem:B-det` — Identify the pairing, its multiplier, determinant and oddness on the actual representation.
- [ ] #24, line 1913, proposition, `prop:direct-residual` — Identify the residual representation, traces, determinant, density and both character factors.

### D. Total toricity

- [ ] #30, line 2279, theorem, `thm:deep-toric` — Apply the cited DDMM criterion to the actual deep-cusp curve and prove the asserted toricity.
- [ ] #33, line 2557, theorem, `thm:ternary-toric` — Apply the cited DDMM criterion in the ternary case with genus and root hypotheses checked.
- [ ] #34, line 2589, lemma, `lem:toric-factor` — Verify cited isogeny/toric-rank facts apply to the specified Jacobian factors.
- [ ] #35, line 2621, corollary, `cor:B-toric` — Derive the exact toric conclusion for B from the preceding results.

### E. Raynaud descent and ordinarity

- [ ] #6, line 678, definition, `def:DO` — Define DO using the actual coefficient embedding and labelled Hodge–Tate weights.
- [ ] #36, line 2667, lemma, `lem:Raynaud-descent` — Instantiate cited Raynaud uniformization, Tate filtration and Galois descent.
- [ ] #37, line 2703, lemma, `lem:Y-rankone` — Establish actual period dimensions, field action and rank one on the labelled quotient.
- [ ] #38, line 2738, lemma, `lem:Y-HT0` — Identify finite action and zero Hodge–Tate weights with the cited comparison.
- [ ] #39, line 2758, proposition, `prop:DO` — Construct the ordinary quotient and verify all DO conditions.
- [ ] #40, line 2789, corollary, `cor:deep-DO` — Derive DO at both cusps from the actual toricity and ordinarity theorems.
- [ ] #42, line 2848, lemma, `lem:local-weightzero` — Check local de Rham classification and finite inertia hypotheses.
- [ ] #43, line 2865, lemma, `lem:pro-p-removal` — Complete principal-unit/pro-p character removal for the actual coefficient ring and groups.
- [ ] #44, line 2894, lemma, `lem:lattice-ordinary-ordering` — Establish integral lattice, rank-one quotient and the specified residual ordering.

### F. Modularity and final comparison

- [ ] #45, line 2936, proposition, `prop:SWcheck` — Verify every hypothesis of the precisely cited Skinner–Wiles theorem on the actual representation.
- [ ] #46, line 3009, corollary, `cor:V-auto` — Apply Skinner–Wiles and prove the stated automorphy and weight conclusion.
- [ ] #47, line 3065, lemma, `lem:promotion` — Check density, compatible polynomials and the cited semisimple comparison for all coefficient places.
- [ ] #48, line 3092, proposition, `prop:full-auto` — Construct the automorphic twist and full compatible-system comparison.
- [ ] #1, line 215, theorem, `thm:intro-finitefield` — Assemble the complete finite-field modularity theorem with exact normalization and all quantifiers.
- [ ] #2, line 275, theorem, `thm:intro-residual` — Assemble the complete residual theorem with precise local and global hypotheses.

## Cited inputs excluded from the independent proof target

- #7, line 727, `thm:input-gprv` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #10, line 860, `thm:input-ddmm` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #11, line 901, `thm:input-raynaud` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #12, line 929, `thm:input-hilbert-galois` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #13, line 993, `thm:input-cft` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #41, line 2812, `thm:SWquoted` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #49, line 3436, `thm:input-hensel` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #50, line 3442, `thm:input-newton` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #51, line 3448, `thm:input-CBN` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #52, line 3468, `lem:input-index-two` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #53, line 3513, `thm:input-poincare-toric` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #54, line 3522, `thm:input-rankone-derham` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.
- #55, line 3537, `thm:input-rankone-global` — use the precise cited result; check applicability and record the dependency. No independent formal proof required.

## Final release gate

- [ ] All 43 internal entries certified at the same frozen revision, or revalidated with unchanged dependency closure.
- [ ] External dependency statements, sources and applications reviewed.
- [ ] Main modularity conclusions faithfully assembled and verified relative to the cited results.
- [ ] Strict build, axiom audit and regression tests pass.
- [ ] User reviews the manuscript-fidelity evidence and approves any merge.

The final claim must be phrased as verification of the original arguments relative to the explicitly stated literature results, not unconditional independent verification of the literature.
