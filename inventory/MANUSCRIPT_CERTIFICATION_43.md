# Manuscript-level certification: 43/43 target

## Scope and baseline

Authoritative source: November 24, 2026 LaTeX manuscript, Pasted text.txt, file_00000000c908822f96b7172b66e7e522, 4634 lines, 188853 bytes. Preserve its statements, existing Lean theorem statements and main. This tracker supplements [MANUSCRIPT_FIDELITY_REGISTER.md](MANUSCRIPT_FIDELITY_REGISTER.md); it is not itself a proof certificate.

Target: 43 internal manuscript statements (including definitions), relative to the 13 explicitly tracked cited inputs. All 43 have supporting development or review. Six historical manuscript statements were certified at frozen revisions: four at bbc5c3a94795f535b47f97da8b488a23d9c33b80 (Run 200), revalidated at Run 203, and two additional statements at 44a80fd7312d8b2515750d3cf1822c54d210a817 (Run 203). One additional certificate is recorded below at Run 252 and two at Run 257; 34 remain open. Run 200: 8988 build jobs, 2318 project audit rows, zero rejected project declarations, strict audit PASS and regression step successful. The intentional negative-test fixture is excluded from project audit counts. These certificates concern the frozen revision, not an as-yet-unverified later head. Run 257 now records nine manuscript-level certificates at frozen verified revisions (see below); 34 remain open.

## Acceptance criteria (each internal label)

1. Freeze the manuscript label, exact statement, and relevant unnumbered arguments; map every hypothesis, conclusion and object to Lean, with explicit equivalences where needed.
2. Use verified Mathlib results when available. For a cited published/arXiv result not formalized, record the exact source, theorem number or location, precise statement and required hypotheses. Express the result as an explicit, typed hypothesis on the relevant mathematical objects, not a custom axiom or an arbitrary proposition. Verify every application and all of its hypotheses. No original conclusion may be assumed.
3. Prove all original mathematical deductions and constructions, including necessary dependency closure; do not treat an abstract algebraic component or a successful compilation alone as a complete statement.
4. Record the Lean declaration, source path, commit SHA, full correspondence review, list of external hypotheses (including transitive dependencies), and successful build and strict axiom/regression audit for that revision. No sorry, admit, sorryAx or custom axioms. Definitions require faithful construction and verification of the relevant properties rather than an artificial theorem proof.
5. Mark certified only after all the above are satisfied. Historical certifications must be checked again at the final revision. Final main theorems must explicitly depend only on original proved deductions and justified literature inputs. Keep PR #2 draft and unmerged unless the user approves merging.

## Internal statement checklist

### A. Local cyclotomic arithmetic

- [x] #3, line 375, lemma, `lem:cyclotomic-local-facts` — Close all normalized valuation, residue and ramification clauses on the manuscript fields.
- [ ] #25, line 2019, lemma, `lem:ratio-field` — Identify the ratio character on the actual global and local Galois groups.
- [x] #26, line 2077, lemma, `lem:center-bounds` — Transport both centre identities and inequalities to the normalized closure valuation.
- [x] #27, line 2123, lemma, `lem:quadratic-coeff` — Transport the complementary Dickson factor valuation; check signs and normalization.
- [x] #31, line 2378, lemma, `lem:ternary-centers` — Verify the assembled ternary statement and the same valuation transport.

### B. Cusp splitting and cluster theory

- [x] #9, line 844, definition, `def:input-clusters` — Identify actual root sets, clusters, additive depths and maximal proper subclusters.
- [ ] #28, line 2170, proposition, `prop:twin-splitting-zero` — Prove complete root family, exact twin and endpoint depths, exhaustion and separation in the specified closure.
- [x] #29, line 2254, lemma, `lem:pair-cluster-parity` — Recheck the existing partition certificate at the final revision. Historical certificate: Run 151; recertified at frozen Run 200; final-head recertification pending.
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
- [x] #21, line 1686, lemma, `lem:odd-N-correction` — Certified at Run 257 relative to explicit GPRV Jacobi and cyclotomic character inputs; see correspondence below.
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
- [x] #42, line 2848, lemma, `lem:local-weightzero` — Certified at Run 257 relative to the cited local algebraicity and reciprocity inputs; see correspondence below.
- [ ] #43, line 2865, lemma, `lem:pro-p-removal` — Complete principal-unit/pro-p character removal for the actual coefficient ring and groups.
- [ ] #44, line 2894, lemma, `lem:lattice-ordinary-ordering` — Establish integral lattice, rank-one quotient and the specified residual ordering.

### F. Modularity and final comparison

- [ ] #45, line 2936, proposition, `prop:SWcheck` — Verify every hypothesis of the precisely cited Skinner–Wiles theorem on the actual representation.
- [ ] #46, line 3009, corollary, `cor:V-auto` — Apply Skinner–Wiles and prove the stated automorphy and weight conclusion.
- [x] #47, line 3065, lemma, `lem:promotion` — Certified in the rank-two Hilbert-compatible-system setting of this manuscript at frozen Run 252, relative to the explicit cited Chebotarev and Brauer–Nesbitt inputs. See correspondence below.
- [ ] #48, line 3092, proposition, `prop:full-auto` — Construct the automorphic twist and full compatible-system comparison.
- [ ] #1, line 215, theorem, `thm:intro-finitefield` — Assemble the complete finite-field modularity theorem with exact normalization and all quantifiers.
- [ ] #2, line 275, theorem, `thm:intro-residual` — Assemble the complete residual theorem with precise local and global hypotheses.

## Run 200 correspondence and completion review

Frozen evidence: commit bbc5c3a94795f535b47f97da8b488a23d9c33b80; [Run 200](https://github.com/MT200024/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-for-Odd-Prime-Power-Denominators/actions/runs/46386732773); job 141738825648, artifact 15361103249. All cited Lean declarations below were individually present as PASS rows in the project audit, using only propext, Classical.choice and Quot.sound (or a subset). No external hypotheses beyond the mathematical hypotheses of these four statements. The valuation is a given rational-valued valuation on the ambient field, exactly as in the manuscript (specialize to the stated algebraic closure and normalization); the existence of the manuscript's local fields and their valuations is not asserted by these three arithmetic lemmas.

- #26 lem:center-bounds (lines 2077–2121): PaperIIClean/DicksonCoefficientValuations.lean, namespace PaperIIClean.Manuscript.CyclotomicCentres.RationalValuation, center_bounds, vnorm_eq_additive, indexed_inverse_difference, normalized_neg. K is the ambient characteristic-zero field; z is a primitive p^a-th root, p prime (odd in manuscript). 0<j and 2*j<p^a is exactly the half-range; j<k suffices because reversing indices negates the difference, and 1-z to a negative exponent has the same valuation by the root-of-unity inverse identity. The first conjunct gives both signed offsets, their equality to twice the root difference, positivity and upper bound; the second gives the exact separation and both sign bounds. vnorm_eq_additive identifies the normalized convention under -log(w p)=1, which implies the nonzero log hypothesis. No additional original statement assumed.
- #27 lem:quadratic-coeff (lines 2123–2159): same file and namespace, quadratic_coeff, positive_factor_order, negative_factor_order, vnorm_eq_additive. p odd and prime, characteristic zero, primitive z, half-range j. Quantified complementary factors H satisfy exactly the stated polynomial equality. Existence is proved by Module26.positive_centre_factor and negative_centre_factor in DicksonQuadraticCoefficient.lean. Module26.D_eval identifies the polynomial with the manuscript's Dickson defining identity. Both valuations equal 2*a minus twice the root difference valuation. The normalization and e_j match #26. No additional original statement assumed.
- #31 lem:ternary-centers (lines 2378–2420): same file and namespace, ternary_centers_assembled, vnorm_eq_additive, indexed_inverse_difference, normalized_neg. Exponent b+1 parametrizes exactly a>=1. Both offset formulas, positivity and upper bound 1, iff for equality j=3^b, both sign distance identities and bounds 2/3, and both complementary-factor identities are assembled. For a=1 distinct pairs do not occur, so the stronger quantified distance bound is harmless. The order-three index is primitive of order 3 by the prime-power root identity; the equality and factor conventions agree with #26–27. No additional original statement assumed.
- #29 lem:pair-cluster-parity (lines 2254–2277): FullBranchClosureParity.lean, PaperIIClean.Manuscript.PairClusterParity.pair_cluster_parity_of_partition. The label fibers give blocks of size at most two, singleton count <=2, strictly smaller multiplicative distances within each twin and greater-or-equal distances across blocks; these are precisely the reversed additive inequalities. The conclusion quantifies every cluster and counts all maximal proper odd children. Audit PASS at Run 200 revalidates the historical certificate.

Still open among the six recent candidates:
- #28 and #32: root_family_depths and root_family_extension_exhaustion in AlgebraicClosureClusters.lean passed Run 200. The new commit 2fe8883cbe512b41457560de09f2538341f696dc adds root_family_twin_disc, root_family_cross_depth, root_family_fixed_depth. Verification and final assembly into the actual completed root construction, with normalized rational parameter, prescribed extension and exact full-branch blocks, remain necessary.
- #56: terminal_depth_large and terminal_depth_ternary passed Run 200. These prove both numerical inequalities but not alone the assertion that these quantities are the depths of the actual roots. Close the dependency on #28 and #32 before marking complete.
- Parallel work on the other 36: #9 def:input-clusters now has additiveDepth, depthRadius_attained, additiveDepth_is_min and mem_polynomialRootSet candidates in FullBranchClosureParity.lean at commit 46ff99cc9df494be9005c7e50e8f6a5ee19b5acb. These remain unverified until the next successful run. The other 35 retain their existing open obligations; no claim of completion.

## Run 203 correspondence review and parallel development A–E

Frozen revision 44a80fd7312d8b2515750d3cf1822c54d210a817, [Run 203](https://github.com/MT200024/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-for-Odd-Prime-Power-Denominators/actions/runs/46389648281), job 141748594265: 8988 build jobs, 2331 project audit rows, 0 rejected project declarations; strict audit and regression tests passed. Four prior certificates revalidated at this revision. Two new certificates recorded:

- #3 lem:cyclotomic-local-facts (lines 375–430): `PaperIIClean.Manuscript.CyclotomicLocalFacts.unique_primes_and_local_degrees` in CompletionDegreeBound.lean gives the unique full and real primes above p, residue degrees one, full and real ramification indices and exact Q_p completion degrees. The exponent a in that declaration is manuscript exponent minus one. The full field is the cyclotomic extension of Q; the real field is the symmetric-sum field defined in RealCyclotomicDegree.lean and identified with the inversion fixed field by the prior fixed-field theorem. The manuscript's odd prime and positive exponent imply the conductor >2. `RationalValuation.root_unity_normalized_value` in CyclotomicRootValuations.lean gives the exact valuation at every primitive p-power root, with exponent s+1 instead of s, for the given rational valuation normalized at p. `reduction_at_prime_above_p` in CyclotomicRamification.lean applies to every p-power root in the integer ring; roots of unity are integral (IsPrimitiveRoot.toInteger for a root of exact order). `away_prime_ramification_and_reduction` in CyclotomicPrimeRamification.lean proves unramifiedness, preserved order of the primitive root and divisibility of residue cardinality minus one, for every prime above a rational prime q not dividing the conductor. This is exactly the away-p condition for prime-power conductor. No additional original conclusion is assumed. Each of the four principal declarations passed the Run 203 strict audit.
- #9 def:input-clusters (lines 844–856): Module34.IsCluster and IsChild in ClosedDiscParity.lean give precisely nonempty closed-disc intersections and maximal proper subclusters; Module41.allChildren and mem_allChildren in FullBranchClosureParity.lean enumerate all children. In the same file, Manuscript.ClusterDefinition.isUberEven, isTwin, depthRadius, additiveDepth, additiveDepth_is_min and polynomialRootSet/mem_polynomialRootSet give the exact parity, twin, attained additive minimum for at least two roots and actual root set of the mapped polynomial. In the separable-polynomial setting specialize E to the algebraic closure, use the given normalized rational-valued valuation, and use the nonzero polynomial hypothesis (automatic for a separable polynomial). All declarations passed Run 203. No geometric conclusion or additional cited theorem is assumed.

#28 and #32: root_family_twin_disc, root_family_cross_depth and root_family_fixed_depth passed Run 203. The remaining work is the actual completion/embedding assembly with the specified normalized valuation, exact rational parameter and root-family existence. #56 depends on that assembly. Do not mark those three complete on the basis of the transport components alone.

Parallel proof-development commits after Run 203 (pending strict verification):
| Batch | Manuscript obligations advanced | Lean declarations and file | Commit |
|---|---|---|---|
| A | #25 lem:ratio-field | CyclotomicQuadraticCharacter.lean: lifted_relative_sign, sign_identified_by_prime_root. Actual normal-overfield sign and its kernel; actual local decomposition restriction and cyclotomic-character identification still needed. | 5c039b7 |
| B | #19 lem:B-irreducible | ResidualFrobeniusDensity.lean: integral_power_not_weight_one, finite_factor_purity_contradiction, no_invariant_eigenline. Purity contradiction for a simultaneous eigenvector, relative to the cited classification/purity hypotheses; geometric application, arbitrary coefficient extension, and dual argument remain. | bc83aaf |
| C | #30, #33 arithmetic prerequisites | CompletedCuspParity.lean: completed_branch_and_cluster_data. Same branch polynomial is monic, correct degree, split with distinct roots, and has complete cluster bound. Genus, geometric DDMM application and factor comparison remain. | 5d16ec8, 0e7fd4b |
| D | #37, #38 lem:Y-rankone and lem:Y-HT0 | RaynaudDescent.lean: faithful_period_line. Actual scalar action is faithful on the rank-one period quotient, with finite image; geometric field action and de Rham descent still required. | f501a3f |
| E | #48 prop:full-auto | Batch9Candidates.lean: twist, twist_trace_det, twist_twice, twist_restrict_kernel. Genuine matrix representation twist and its arithmetic identities; automorphic twisting and all-place comparison remain to be instantiated. | cdc4a2e |

All 43 internal statements retain their original hypotheses and conclusions. These five batches advance independent obligations, not all 35 complete proofs. Further development remains required. Main, authoritative LaTeX and prior theorem statements are unchanged.

## Run 210 strict baseline and Level 3 proof development

Frozen commit d4285382d4e725a476541aee8e8558554d02fc17; [Run 210](https://github.com/MT200024/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-for-Odd-Prime-Power-Denominators/actions/runs/46393947269), job 141763066145. All 8988 build jobs passed, 2354 project audit rows passed with zero rejected; strict audit and regression tests passed. All eleven principal A–E declarations listed above passed individually. The canonical intermediate-field algebra instance repairs in 3f6eb7d and d428538 are included. This is Level 2 only; six prior manuscript certificates stand, and 37 remain open.

Subsequent Level 3 developments (not yet audited):
- 823d73b, CompletedCuspParity.lean, Module42.normalized_completed_cusp_family: combines actual completed Hensel root family with rational parameter depth, root exhaustion in the target, both exact twin displacement/pair formulas and strict bounds, simple root depth, exact twin-disc membership, cross-block separation and fixed-root depth data. Hypotheses are an embedding of the constructed completion into the target and equivalence/normalization of the target valuation on that completion. Remaining for #28, #32 and #56: obtain and identify these data in the specified local algebraic closure; specialize to the large-prime and ternary bounds and verify full statement correspondence. No new certificate claimed.
- 7dda10f, CyclotomicPrimeRamification.lean, Manuscript.RatioField.prime_power_finite_decomposition_full and prime_power_finite_stabilizer_top: use the actual unique prime above p to show the whole finite automorphism group fixes it. Remaining for #25: restrict the absolute decomposition group onto the finite relative quadratic quotient and identify its residual cyclotomic character.
- 7890061, ResidualFrobeniusDensity.lean, Manuscript.PurityObstruction.invariant_line_character and rank_two_irreducible_from_purity: construct the rank-one character of every proper nonzero invariant submodule in rank two, then derive irreducibility by the weight obstruction. Remaining for #19: identify purity and rank-one classification on the actual labelled geometric factor over arbitrary finite coefficient extensions and its dual. No geometric applicability is silently assumed.

Runs 211–213 are pending at the time of recording. Prior declarations and manuscript statements preserved. No merge into main. The 37 open statements are not represented as completed by these components.

## Further independent Level 3 development

Run 216 failed only in CompletedCuspParity.lean on root-label binder elaboration. Repair bb95afc explicitly types the labels and includes the target embedding and valuation; no mathematical conclusion removed. Independently of this repair:
- 515eb3f, EulerQuotientGeometry.lean, Manuscript.DicksonQuotient.quotient_adjoin_u_top and quotient_u_integral: establish the actual intermediate field generated by Z,W, recovery of x after adjoining U, and a monic quadratic satisfied by U. Advances #15 prop:Dickson-quotient. Still required: actual normalized Euler function field, involution and fixed-field equality, exact genus and Jacobian factor.
- 710de2a, RaynaudTorsionAlgebra.lean, Manuscript.RaynaudNaturality.boundary_natural: construct the induced lattice and period quotient maps and prove naturality of the finite-level boundary under compatible additive endomorphisms. Advances #36 lem:Raynaud-descent. Still required: inverse-limit equivariance and the geometric Galois action and descent, rationalization and comparison.

All additions await strict verification. Six of 43 manuscript certificates remain recorded at earlier verified revisions. No remaining manuscript statement is marked complete solely because proof components were deployed. Main and the manuscript are preserved.

## Focused milestone: local arithmetic and cluster theory only (10/43)

User priority (updated): the ten local statements remain the first certification milestone; develop independent geometry, toricity, Raynaud and automorphic arguments in parallel. Reuse the existing modules and do not weaken statements or add custom axioms. Six historical certificates (#3, #9, #26, #27, #29, #31) remain frozen; four open labels are #25, #28, #32, #56.

- #25 lem:ratio-field: the finite decomposition stabilizer result compiled at Run 223 (strict audit not reached). Need the actual absolute/local Galois restriction and mod-p cyclotomic character identification.
- #28 prop:twin-splitting-zero, #32 prop:ternary-twins, #56 prop:terminal-strict-audit: use Module31 Hensel root families, Module32 scale completion, Module38 finite p-adic embedding, Module35 root exhaustion, Module37 parity and Module39 valuation extension/transport. Commit 520d736 proves the actual finite completion embeds over Q_p in AlgebraicClosure Q_p; e7c3497 assembles the full branch root set, cardinality and odd-child bound in that closure with an extending valuation. These two additions require successful compilation and strict audit. Still needed: rational normalization/identification of the extension, exact twin/endpoint depth assembly and signed specializations, including the manuscript's exact terminal bounds. No new certificate claimed until the full correspondence is verified.
- The other 33 labels are parallel proof-development targets, but do not count them as certified until full statement correspondence and the strict audit pass.

## Parallel integration while prioritizing the ten local statements

- 492fac0: GPRVDatumArithmetic.lean, both_correction_factors_trivial (#21). Derive triviality of the doubled cyclotomic factor from its actual fixing action on the primitive doubled root and combine with the Jacobi density argument. GPRV's exact Jacobi evaluation, character identification and density still require instantiation.
- 814366e: Batch9Candidates.lean, ordinary_from_raynaud_period (#37–39) uses period_rank_one_and_character and ordinary_from_period_line to construct the ordinary quotient from the finite period action. The actual geometric period quotient and Hodge–Tate comparison remain necessary. ddmm_arithmetic_prerequisites (#30, #33) combines monicity, splitting, distinct roots, the full cluster condition and numerical degree 2g+2 with g>=2 for the same completed branch polynomial. Geometric genus, DDMM applicability and reduction remain outstanding.
- becd990: ResidualFrobeniusDensity.lean, promotion_all_coefficient_places (#47, #48) applies the existing representation-level promotion at each coefficient place, allowing the good-prime comparison set to depend on the place. Chebotarev, semisimple comparison and compatibility on actual systems are explicit inputs, not newly asserted.
All four declarations await compilation and strict verification. These are proof integrations, not new manuscript certificates. Main and existing theorem statements preserved.

## Focused total-toricity certification (#30, #33, #34, #35)

Run 232 at c001eb4: build passed but the strict audit rejected normalized_completed_cusp_family (sorryAx dependency). The negative-test fixture's four deliberate failures are separate. The arithmetic declarations ddmm_arithmetic_prerequisites, padic_closure_branch_and_clusters, both_abelian_parts_zero and all_factors_totally_toric have individual PASS rows. Repair e74a217 explicitly applies the existing root exhaustion and disc hypotheses, preserving the theorem statement; strict verification is pending.

- #30 thm:deep-toric and #33 thm:ternary-toric: commit 83c9462 adds manuscriptBranch_map, completedBranch_map_to_manuscript and manuscript_branch_ddmm_data in CompletedCuspParity.lean. The actual polynomial (Z-2)(D_N(Z)+2-4xi) in AlgebraicClosure Q_p is identified with the signed completion polynomial, with monicity, separability, exact degree, exhausted finite root set, and all-cluster odd-child bound. The numerical genus candidate is >=2. These additions await verification. Required for certification: identify the extending valuation with the prescribed local valuation, instantiate the actual hyperelliptic curve and genus, apply precisely cited DDMM(D2) to its Jacobian, and identify the primitive isogeny factor. The toricity conclusion is not assumed or certified by these arithmetic facts alone.
- #34 lem:toric-factor: the already audited numerical deduction both_abelian_parts_zero / all_factors_totally_toric proves the equality of toric ranks with dimensions from additive ranks and dimensions. Required: faithful types for the abelian varieties, isogeny factor and semistable reductions after finite extension; instantiate input-poincare-toric and splitting of the reduction torus. No new arithmetic lemma is needed for that dimension argument.
- #35 cor:B-toric: the manuscript uses input-raynaud (Mumford Jacobian split totally toric) and #34. Required: actual normalized Euler curve and identification of B as its isogeny factor, and exact application of the cited theorem. Not a proof of existence of Mumford reduction.
No new full certificates. Prior six certificates remain historical and require revalidation on the final audited revision. Main and manuscript preserved.

## Exact signed-cusp certificate assembly (#28, #32, #56)

Run 236 failed at a single redundant tactic in CompletedCuspParity.lean:362; repair 98002a4 removes that tactic by applying embedding injectivity directly. Commit 7653924 introduces signed_terminal_root_audit, using normalized_completed_cusp_family and deep_general. For either signed cusp and the exact manuscript large-prime or ternary depth hypothesis, this proves distinct labelled roots and exhaustion, exact twin and simple depths, strict depth bounds, simple-root lower bounds 1 or 2, twin-disc membership, cross-block separation and the extra fixed root at 2. Both commits require successful compilation and strict audit. Still outstanding: the prescribed p-adic closure embedding and its normalized valuation compatibility, the exact correspondence of the mapped signed polynomial with Q_xi, and specialization review including all ternary block distances. Do not mark #28, #32 or #56 certified before these obligations are discharged. No new modules or original theorem statement changes. The ratio-field lemma #25 remains open independently.

## Toward 10/43 then 14/43: exact cyclotomic character and cusp proof repair

Run 240 (7d90226) passed 8988 build jobs but failed the strict audit: 2485 project rows, 2483 passed, normalized_completed_cusp_family and its dependent signed_terminal_root_audit rejected for sorryAx. No new full certificates. Commit cf5fe0b adds absolute_modp_cyclotomic_ratio in CyclotomicQuadraticCharacter.lean: identifies the actual primitive-root autToPow character in a normal overfield with the lifted relative sign, derives its two values and fixing kernel. Compilation and audit pending. The absolute decomposition-group restriction still needs an actual local-to-global argument; do not assume surjectivity as an original conclusion. Commit df3cfff repairs the twin-disc equality by explicitly naming both values and uses Lean.Meta.forEachSorryM diagnostics to locate any remaining synthetic sorry terms, without changing the strict audit. Both cusp declarations remain unverified until a successful strict audit and exact local normalization correspondence. The four total-toricity statements remain the subsequent milestone; the branch-polynomial DDMM prerequisites passed individually at Run 237. Main and original manuscript preserved.

## Parallel certification of geometry, toricity and Raynaud ordinarity

The 27 internal labels in sections C–E are active parallel targets alongside the four remaining local statements. Run 246 compiled all 8988 jobs; 2488/2490 project audit rows passed. absolute_modp_cyclotomic_ratio passed individually; two cusp declarations were rejected for sorryAx in their types. Repair a1f2d89 binds target embedding and valuation explicitly (Run 247). No new manuscript certificate yet.

- #15 prop:Dickson-quotient: d73a863 adds quotient_relative_degree_le_two. The field generated by the actual Z,W coordinates becomes the whole function field after adjoining U; its monic quadratic bounds the degree using a Mathlib power basis and minpoly divisibility. Remaining: exact involution fixed-field identification, geometric genus and Jacobian realization.
- #36 lem:Raynaud-descent: f7b5f84 adds tateAction, periodMap_natural_at_level and period_kernel_preserved, extending the proven finite-level boundary naturality to the compatible Tate systems. Remaining: instantiate the geometric uniformization and Galois descent, rational Tate sequence and coefficient-field action. #37–39 continue to depend on that actual quotient.
- #30 and #33: 23426ec adds ddmm_two_cusp_arithmetic for the actual polynomial (Z-2)(D_N(Z)+2-4xi) under the manuscript's disjunction of large-prime or ternary depth conditions at zero or one, deriving monicity, separability, degree and cluster bound. The valuation is an extending valuation; prescribed valuation equivalence, geometric genus and DDMM application are not certified. #34–35 still require actual isogeny and semistable-reduction data.

These new proofs await build and strict audit. No claim that any of the 27 manuscript labels is certified merely by these supporting components. Preserve main, existing mathematical statements, and authoritative LaTeX; PR remains draft.

## Run 252: full strict baseline and seventh manuscript certificate

Frozen revision dd4d8e77362c94d4195622280a2c497de29eac7d; [Run 252](https://github.com/MT200024/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-for-Odd-Prime-Power-Denominators/actions/runs/46477304231), job 142054806010. 8988 jobs completed; 2502 project declaration audit rows PASS, zero rejected; strict audit and regression step PASS. The six historical certificates are revalidated on this revision by the complete audit (including the principal declarations listed in Run 200/203 reviews). The seventh certificate is #47 in the rank-two setting of the paper:

- #47 lem:promotion, manuscript lines 3065–3090. File PaperIIClean/ResidualFrobeniusDensity.lean, PaperIIClean.Manuscript.Promotion.promotion_all_coefficient_places and compatible_representations_promotion. Both are PASS rows at the frozen revision. The two systems are actual Mathlib group representations on two-dimensional coefficient spaces (coordinate bases, available for the rank-two systems in this paper). The coefficient field E, injective coefficient maps f and g j into the source and all target coefficient fields, and P,Q over E encode compatible Frobenius polynomials. The source intertwiner e0 is the stated isomorphism at lambda0; the proof constructs conjugacy and derives equality of characteristic polynomials via LinearEquiv.charpoly_conj, rather than assuming equality. The good j index set for each target place is the intersection of good primes of both systems at lambda0 and lambda, omitting both finite ramification sets and coefficient characteristics; the four characteristic polynomial hypotheses are precisely the defining compatibility at these places. The good Frobenius representatives fr and conjugacy saturation encode the cited Chebotarev density statement after these finite omissions. The hssR/T invariant-complement conditions express semisimplicity; hcontR/T express continuous actions. hCBN is precisely the continuous semisimple comparison (thm:input-CBN, lines 3448–3464; Chebotarev and Brauer–Nesbitt) restricted to rank two, with the continuity, semisimplicity, density and characteristic-polynomial equality arguments all supplied. The injection of f transports equality to E and then each g j. The returned intertwiner for every j is the asserted representation isomorphism. The Hilbert representation and its system are given in the lemma's hypotheses, not constructed here. No additional original result assumed, no unauthorized axioms. This certification is contextual to the two-dimensional systems of Paper II; no claim of formalizing arbitrary-rank automorphic systems or independently proving CBN. Total: 7/43; 36 open.

New proof candidates after this frozen audit:
- 4d12c92: #42 lem:local-weightzero, OrdinaryPrincipalUnits.lean, inertia_finite_with_finite_factor. Uses the precise local algebraicity formula of input-rankone-derham with the finite-order character retained on the open subgroup, chooses representatives of its finite quotient by compactness, and bounds the character range by a product of two finite sets. The local reciprocity image equality is the explicit cited input.
- c2f7bd8: #21 lem:odd-N-correction, GPRVDatumArithmetic.lean, odd_correction_all_places. Uses GPRV Lemma 9.3 (norm raised to delta=0 for c=0), Definition 8.8 (fixing kernel of doubled cyclotomic root), Chebotarev on all representatives including conjugates, and the actual odd doubled-root identity. The theorem is quantified over coefficient places. The exact external input applicability and audit must be reviewed.
- bc80570: #56 prop:terminal-strict-audit, CompletedCuspParity.lean, terminal_twins_in_actual_completion. Constructs the rational-valued valuation normalized at p on the actual Hensel completion, proves exact twin depth and strict inequality for both signs and exhausts the polynomial roots. The ambient prescribed algebraic-closure comparison and the #28/#32 full correspondence remain open. The existing terminal_depth_large and terminal_depth_ternary and signed_terminal_root_audit passed Run 252.

These candidates await strict verification and are not yet new certificates. Preserve original LaTeX, existing mathematical statements and main.

## Run 257: nine manuscript-level certificates

Frozen revision 9d9a62fef808ada7f47956ba64564e46f7fd0353, [Run 257](https://github.com/MT200024/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-for-Odd-Prime-Power-Denominators/actions/runs/46492414481), job 142108217245. 8988 build jobs; 2521 project declaration audit rows PASS, zero rejected; strict audit PASS and regression step successful. Two new certificates relative to the manuscript's explicitly cited external results:

- #21 lem:odd-N-correction (lines 1686–1707), PaperIIClean/GPRVDatumArithmetic.lean, Manuscript.OddCorrection.odd_correction_all_places, both_correction_factors_trivial, odd_double_root_identity, correction_exponent. The odd conductor N=2*b+1, primitive doubled root u of order 2N, u^2 primitive of order N, and the G_F_N action fixing u^2 express the actual cyclotomic character setting. The finite cyclotomic automorphism action is obtained by restricting the absolute group to the normal doubled cyclotomic extension. The hKappa kernel equality is GPRV Definition 8.8, not assumed triviality; odd_double_root_identity proves u=-(u^2)^(b+1), hence the action fixes u, and the kernel criterion gives kappa=1. The hJacobi formula is GPRV Lemma 9.3 with c=0 integral (the second Boolean false), so the exponent is zero and every indicated Frobenius value is one. Take fr indexed by the good Frobenius conjugates, with norm constant on each conjugacy class; the character formula holds on these conjugates because a scalar character is conjugacy invariant, and their union is dense by Chebotarev after omitting primes dividing N and the coefficient characteristic. Continuity and the T2 coefficient field imply the character is trivial on the whole group. m is the exponent (d-b)N=m from the shifted parameters, checked by correction_exponent. All coefficient places are quantified; the two scalar characters are their actual rank-one realizations, supplied by the cited definitions/evaluation, not arbitrary assumptions of triviality. This is the original deduction relative to those inputs, not an independent formalization of GPRV's motive constructions. The principal declaration passed Run 257 with only the three permitted axioms.
- #42 lem:local-weightzero (lines 2848–2864), PaperIIClean/OrdinaryPrincipalUnits.lean, Manuscript.LocalWeightZero.inertia_finite_with_finite_factor. The hypothesis of de Rham and all labelled weights zero is used through the precise local algebraicity formula of thm:input-rankone-derham (lines 3522–3534; Serre, Abelian l-adic representations, III.1–2; Local Fields XIII): on the open subgroup H of the compact abelian unit group U, the reciprocity character chi equals a finite-order factor eta times the product of labelled algebraic factors raised to the integer weights. hformula retains eta, hEta expresses finite order/finite image, hweight says every exponent is zero. The normality of H is automatic because U is abelian. hrec is local reciprocity identifying the character image of inertia with that of units. The proof eliminates the algebraic factors, takes a finite set of coset representatives (open subgroup of compact U has finite index), and bounds the full image by the product of two finite sets, then transfers it to inertia. It does not assume finite inertia. No claim that the p-adic Hodge classification itself was independently formalized. Principal declaration PASS Run 257 with only the three permitted axioms.
- #56 remains open: terminal_twins_in_actual_completion PASS Run 257, giving actual Hensel roots, exhaustion, exact depth and strict inequality in the normalized finite completion. The normalized valuation comparison for the prescribed algebraic closure remains necessary for full #28/#32/#56 fidelity.
- #25: 7e0a2b1 adds cyclotomic_relative_completion_degree_two in CompletionDegreeBound.lean, deriving exact relative local degree from actual ramification tower and global degree, and 3600e40 adds cyclotomic_completion_has_involution. Both await audit; still identify its action on the embedded primitive pth root and the restriction to the actual global decomposition group.
Total: 9/43 certified at frozen revisions relative to the cited inputs; 34 open. No manuscript edits or merge.

## Parallel completion of #28, #32 and #56: prescribed closure valuation

Three proof developments after the nine frozen certificates at Run 257:
- 38fb5da: AlgebraicClosureClusters.lean, Manuscript.CuspValuationTransport.normalized_padic_valuation_unique. Convert rational-valued valuations to real multiplicative absolute values via p raised to their logarithmic value. Use the pinned Mathlib spectralNorm_unique_field_norm_ext theorem (Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean) on the actual algebraic extension of the complete ultrametric p-adic base. Agreement is required only on the prescribed base and normalized at p, not on the auxiliary completion.
- 4afa376: CompletionDegreeBound.lean, Module38.padicEmbedding_preserves_valuation_equiv. Relate the p-adic and rational adic unit balls via the actual continuous algebra equivalence and Mathlib padicEquiv_bijOn, then use the proved ramification power identity completion_value_all.
- b2c79e0: CompletedCuspParity.lean, Module42.prescribed_closure_embedding_compatible, mapped_cusp_polynomial_eq, terminal_roots_prescribed_closure. Construct an embedding over Q_p, establish the exact valuation comparison by norm uniqueness, identify the signed Dickson polynomial, and apply signed_terminal_root_audit. The combined certificate includes every root, two-root disc membership, individual and pair depths, simple-root depth, cross-block bounds and the fixed root at both cusps. The closure valuation is prescribed on the base and normalized at p; neither the extension compatibility nor the root conclusions are assumed.

All three developments are pending compilation and strict audit. Full manuscript correspondence still requires checking the choice of primitive root (the current theorem constructs one in the closure, whereas a preassigned primitive root may require reindexing or choosing the embedding to match it), and the exact large-prime and ternary specialization and block interpretations. Do not mark #28, #32 or #56 certified until that review. No change to the nine historical certificates or main. Ratio-field repair 9a9615b is included and Run 262 is pending.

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
