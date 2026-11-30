# Coordinated remaining formalization — batch 1

Authoritative manuscript: the full LaTeX source uploaded November 24, 2026,
`Pasted text.txt`, file ID `file_00000000c908822f96b7172b66e7e522`.
All 56 labelled statements were re-inventoried across lines 1–4634.
Baseline: main `d1f27e1`, workflow #5: 47 source modules, 1153 imported
kernel declarations, 0 rejected, 8972 build tasks.

## Candidate results in this batch (not yet compiled)
- LocalCyclotomicCompletion: restrict the actual scale prime, extend the
  global embedding to the two adic completions, prove commutativity,
  finiteness and normalized valuation comparison on embedded global elements.
  Uses pinned Mathlib RamificationInertia.Valuation and Completion.FinitePlace.
  The identification of the rational completion with the specified Q_p and
  the exact real-cyclotomic local degree still require verification.
- ClosedDiscParity: actual finite closed valuation disc clusters, nesting,
  disjoint maximal children, realization of a twin as a disc, closure of
  large clusters/children under the pairing, and the two-odd-child bound.
  The pairing is an explicit mathematical description of the separated
  twin/singleton partition, not an assumed conclusion about children.
- FullBranchPolynomial: full root exhaustion and count after adjoining the
  fixed root 2, strict pair depths and both signs of the fixed-root formula.

## Remaining obligations by manuscript section

| Labels | Remaining mathematical dependencies |
|---|---|
| lem:cyclotomic-local-facts | completion maps, rational p-adic identification, real-subfield local degree, unramified reduction; existing cyclotomic arithmetic retained |
| lem:GPRV-applicability, prop:normalization, lem:GPRV-frob-convention, thm:input-gprv | actual hypergeometric motives and finite-field trace normalization; parameter algebra available |
| prop:euler, prop:Dickson-quotient, def:B, prop:RM-algebraic, lem:labelled-graph | function fields and normalized curves, Jacobians, cohomological quotient, endomorphisms, descent, primitive factor and dimension |
| lem:B-irreducible, lem:Euler-trace-direct, lem:odd-N-correction, prop:B-GPRV | geometric irreducibility, comparison with GPRV realization, actual Lefschetz trace, Jacobi motive, index-two descent |
| lem:B-det, prop:direct-residual, lem:ratio-field, thm:intro-residual | polarization/Rosati, actual Galois systems and semisimplification, determinant and cyclotomic character comparison |
| def:input-clusters, lem:center-bounds, lem:quadratic-coeff, prop:twin-splitting-zero, lem:pair-cluster-parity, lem:ternary-centers, prop:ternary-twins, prop:terminal-strict-audit | root-family arithmetic largely developed; batch attempts local extension, full root-set and disc combinatorics; still instantiate full partition in algebraic closure and audit exact manuscript statements |
| thm:input-ddmm, thm:deep-toric, thm:ternary-toric, lem:toric-factor, cor:B-toric | actual hyperelliptic Jacobian, DDMM toric criterion, Poincare reducibility and Neron-model reduction |
| def:DO, thm:input-raynaud, lem:Raynaud-descent, lem:Y-rankone, lem:Y-HT0, prop:DO, cor:deep-DO | actual Raynaud sequence, descent, finite quotient, rank, de Rham weights; supporting algebra exists |
| thm:SWquoted, lem:local-weightzero, lem:pro-p-removal, lem:lattice-ordinary-ordering, prop:SWcheck, cor:V-auto | Skinner–Wiles theorem, local class field theory, rank-one de Rham classification, actual stable lattices and representations |
| thm:input-hilbert-galois, thm:input-cft, lem:promotion, prop:full-auto, thm:intro-finitefield | Hilbert automorphic compatible systems, global class field theory, Chebotarev/Brauer–Nesbitt, exact trace and normalization |
| thm:input-hensel, thm:input-newton, thm:input-CBN, lem:input-index-two, thm:input-poincare-toric, thm:input-rankone-derham, thm:input-rankone-global | imported mathematical inputs need exact Lean correspondences and independent proofs or verified upstream declarations; specialized Hensel and representation algebra do not certify full quoted statements |

The existing cumulative alignment TSV remains the statement-by-statement
historical record. No statement is promoted to fully verified solely by
a kernel-axiom pass. All mathematical source files added here are candidates
until GitHub Actions succeeds. External geometric/automorphic results
are not declared as Lean axioms. This batch does not certify the main theorem.

## Run #6 and follow-up
Run #6 failed with nine diagnostic messages concentrated in three source issues: the rational cast of a discrete logarithm, the scale-place notation and dependent instances, and parsing of the positive-cusp conjunction. ClosedDiscParity compiled. The follow-up corrects these source issues and adds full branch degree, splitting, root multiplicity, exhaustion in arbitrary extension fields, and the signed polynomial identity. These additions remain candidates until the new strict build succeeds.

### Full branch clustering
CuspBranchClusters.lean adds the explicit fixed-point/twin involution on all indexed roots, including the fixed branch root. Its discrete threshold uses the ceiling of the rational depth times the negative logarithm of the rational prime. The candidate supplies the separated partition to the closed-disc parity theorem, with no extra child-decomposition assumption. This is the arithmetic part of lem:pair-cluster-parity, thm:deep-toric and thm:ternary-toric. The geometric DDMM criterion and valuation-preserving base change to the algebraic closure are still outstanding.

## Runs #7 and #8
Both compiled LocalCyclotomicCompletion and ClosedDiscParity successfully; FullBranchPolynomial reported the same three errors. CuspBranchClusters was blocked by its import. The current batch repairs all three reported errors, without changing their theorem statements (the root-set declaration requires a local classical decidable equality). ExtensionClusterParity transports the actual finite pairing across an embedding of fields with compatible valuations and an order-preserving value-group map, allowing arbitrary disc centres in the extension. PadicBaseCompletion identifies the rational place with p and constructs the finite embedding of the usual Q_p into the chosen completion. All new and repaired statements remain candidates pending CI. The actual extension valuation on the algebraic closure, exact real-cyclotomic local degree, and all geometric/automorphic obligations remain outstanding.

## Algebraic-closure extension
AlgebraicClosureClusters.lean uses Mathlib's local-ring domination theorem to construct an extending valuation (equivalent on the original field), realizes its value-group comparison for a surjective source valuation, and transports the separated pairing to actual closed discs in the algebraic closure. The adic completion valuation is surjective by pinned Mathlib. These five candidate theorems are not yet compiled. The identification with the prescribed normalized p-adic valuation and the geometric DDMM theorem still require their own verification. Run #9 was still compiling at the time this addition was prepared; no new diagnostics were available.

## Run #9 and ramification batch
Run #9 compiled LocalCyclotomicCompletion, ClosedDiscParity and FullBranchPolynomial. Its 27 errors were in CuspBranchClusters (26 diagnostics, including cascading section-variable errors) and PadicBaseCompletion (one coercion mismatch). This patch explicitly includes the primitive-root, oddness and valuation-log hypotheses required by the cluster statements and removes the notation/coercion issues. It also includes the proof-only compatibility hypotheses in the extension and algebraic-closure arguments. The new CyclotomicPrimeRamification module exposes exact ideal-theoretic results for the full cyclotomic field directly from pinned Mathlib: uniqueness, inertia one, ramification index equal to the totient, and unramifiedness and residue degree away from the conductor. These are partial components of lem:cyclotomic-local-facts, not a certification of the exact real-subfield completion degree. Run #10 remained in progress when this patch was prepared. No existing verified main-branch theorem is modified.

## Run #18 and full branch closure parity
Run #17 compiled seven of the eight new modules; its two messages arose from the missing explicit element in IsUnit.of_map. Commit d0f0851 supplies that element without changing the theorem. Run #18 completed the Lean build successfully; the strict audit was still running at preparation time. Module41 (candidate) enumerates all maximal proper subclusters of the finite root set in the algebraic closure, identifies that root set with all roots of the full branch polynomial, establishes the root count, and combines Modules35, 36 and 39 to bound the number of odd children. This supplies a further arithmetic component of def:input-clusters, lem:pair-cluster-parity, thm:deep-toric and thm:ternary-toric. It still assumes the constructed cusp root family and surjective discrete valuation, and does not prove the normalized geometric DDMM criterion, the Jacobian assertions, or the main automorphic theorem. No manuscript changes or promotion to fully verified status.

## Runs #18–19
Run #18 passed compilation (8980 jobs, 55 source modules) and strict audit/regression tests. Run #19 failed in Module41 because notation R.image and S.card and f.injective were parsed as identifiers, with cascading missing section variables. Use explicit Finset.image and parenthesized notation projections; theorem statement and hypotheses are unchanged. Module41 remains a candidate pending CI. No geometric or manuscript-wide certification is inferred.

## Run #18 strict audit and arithmetic completion bridge
Run #18 completed successfully: 55 modules, 8980 jobs, 1362 audited kernel declarations, zero rejected; only the standard allowed foundational axioms. Run #20 tests the existing Module41 notation repair and was still compiling when Module42 was prepared. Module42 connects the rational depth conditions to Module32's completed cusp family, Module39's actual surjective completion valuation, Module41's cluster bound, and the signed full Dickson polynomial. It adds a general depth result and the p>=5 and ternary specializations; these are candidates until CI succeeds. It does not assert geometric reduction, does not replace the manuscript hypotheses, and still requires the comparison with the prescribed normalized local field and the DDMM theorem. No main or LaTeX change.

## Runs #20–21
Run #20 passed compilation and strict audit (1378 declarations), including Module41.full_branch_closure_parity. Run #21 failed in Module42 at the untyped conditional notation precheck, with cascading elaboration failures and a notation projection error. Use a typed perturbation definition as in Module32, a characteristic-zero proof via the actual embedding (Module32's instance is local), and explicit signed-parameter algebra. These are candidate corrections only; the mathematical scope is unchanged. No LaTeX or main changes.

## Run #22 and rational-parameter certificate
Run #22 succeeded at eb13c82: 57 modules, 8982 jobs, 1407 imported audited declarations (1054 theorems, 347 definitions, 6 inductive/constructor/recursor declarations), zero rejected. Both Module41 and Module42 principal declarations passed. The correction for run #21 changed notation and characteristic-zero construction only; the actual polynomial and depth assumptions are preserved. Module43 is a new candidate combining the finite Q_p embedding, monic/split/separable full branch polynomial of degree p^a+1, and the all-cluster bound, with a canonical cyclotomic field and cusp selection from the original rational xi disjunction. This directly supports the arithmetic portion of thm:deep-toric and thm:ternary-toric, not their conclusions about Jacobians. The manuscript's a>=1 or a>=2 geometric ranges, normalized local valuation identification, exact real-subfield local degree and DDMM theorem remain separate. No existing declaration is edited. No main or LaTeX change. New declarations pending CI.

## Run #23
Compilation reached Module43 and reported eight cyclotomic instance synthesis failures in its canonical sections. Pinned Mathlib CyclotomicField.isCyclotomicExtension requires NeZero of the cast in the base field. Supply explicit local rational nonzero instances for both prime-power cases, proved from primality or positivity. No theorem statement or existing verified module changed. Candidate correction pending CI.

## Run #24 and real cyclotomic degree
Run #24 reproduced all eight cyclotomic-instance diagnostics from #23. Pinned Mathlib's CyclotomicField.isCyclotomicExtension is an explicit proved instance. Register it locally for each canonical prime-power field, with transparency relaxation limited to that instance proof; no new hypothesis or existing theorem statement is introduced. Module44 attempts the actual inversion order, the index two of the symmetric-sum subfield and its global totient/2 degree using the previously proved fixed-field identity. This is a further component of lem:cyclotomic-local-facts, not a proof of the exact completion degree. All new declarations remain candidates pending CI. The DDMM geometric criterion and the normalized valuation comparison remain outstanding. No LaTeX or main changes.

## Run #25 and real subfield prime descent
Run #25 compiled Module43 successfully; Module44 alone failed with two diagnostics. The strict audit was skipped. Repair the inversion-order proof by changing only the first factor in z*z, and use the canonical subgroup Fintype rather than an unrelated choice of Fintype for the cardinality theorem. No existing theorem statement changed. Module45 is a candidate proof of unique-prime descent by lying-over, residue-degree-one descent by the inertia tower formula, and exact ramification index by the global ramification-inertia sum for the real cyclotomic subfield. It does not yet identify the completion dimension with the ramification index or formalize DDMM geometry. Prior successful strict audit is run #22 (57 modules, 1407 declarations). All new proof repairs and Module45 pending CI; no LaTeX or main changes.

## Run #26 and completion dimension bound
Run #26 compiled Modules43 and 44 successfully, with five diagnostics confined to Module45. The strict audit was skipped. Repair the residue-degree factor selection and replace the dependent Unique instance by an explicit equality of each prime-index subtype with the chosen index, followed by Finset.sum_eq_single. No theorem statement is changed. Module46 is a candidate upper bound on local dimension, obtained from the dense tensor-product map used in pinned Mathlib's finite-place finiteness proof and its finite-dimensional rank-nullity identity. It specializes to the actual real subfield and the restricted rational completion (identified with Q_p by Module38). The reverse bound, identification of normalized valuations in the algebraic closure, and the geometric DDMM criterion are still outstanding. The prior strict audit remains #22. No LaTeX or main changes. All additions pending CI.


## Run #48 — chart overlap repairs
Run #48 failed with four diagnostics in Module49: two implicit-transparency failures for AdjoinRoot.lift_of on the base coordinate and two definitional-equality goals after localization of the second coordinate. The candidate repair uses full transparency locally for the two rewrite proofs and closes the two remaining definitional equalities. No statement changes. The overlap equivalence remains unverified until compilation and strict audit pass; the glued curve and geometric DDMM implication remain outstanding. No new manuscript correspondence certification.


## Parallel mathematical development: Modules 54–70 (2026-11-29)

Run #87 at ad644db succeeded (8986 build jobs; 1849 audited declarations,
0 rejected; strict audit PASS). It certifies the chart overlap algebra
and its coefficient restriction formulas, not the Čech-to-sheaf
cohomology identification or the complete genus formula.

The following new code is submitted in independent mathematical blocks
in the existing source files; the CI commits are cumulative on the draft
branch, so a failed prerequisite can block compilation of later modules.
Do not infer verification from the existence of a numbered namespace.

| Planned module(s) | Candidate work / existing dependency | Outstanding mathematical obligation |
|---|---|---|
| 54 | TwinClusterParity: even-degree combinatorial rank criterion, conditional on odd-child incidence identity | Incidence on actual clusters and DDMM geometric rank theorem |
| 55 | LabelledGraphTransfer: Bezout polynomial projector and its actual range | Jacobian construction, faithful cohomology and geometric primitive factor, Poincare reducibility, Neron reduction |
| 56 | RaynaudTorsionAlgebra: actual torsion groups, boundary homomorphism to Y/nY, injection, surjectivity, exactness | Analytic uniformization, torsion-lattice hypotheses for B, inverse limit and Tate module |
| 57–58 | RaynaudDescent: quotient operators, multiplication, identity, commuting endomorphisms, triviality on splitting subgroup, rank-one linear equivalence | Actual representation, descent inputs and scalar extension to labelled coefficient spaces |
| 59–60 | RaynaudDescent: rank-one unit character and finite image via finite quotient | Actual p-adic Hodge comparison, geometric ordinary quotient |
| 61–62 | ResidualDescentAndPairing: residual unit ratio in either ordering, kernel and local/oddness checks | Actual residual semisimplification and arithmetic identification |
| 63 | GPRVGeometricIrreducibility: transfer of irreducibility for Mathlib representations under restriction and scalar twist | GPRV geometric absolute irreducibility, cohomological realization and dual comparison |
| 64 | LocalOrdinaryAlgebra: quotient reduction modulo an ideal, split exactness, equivariance | Actual stable integral lattice, rank-one freeness and composition factors |
| 65–66 | PrincipalUnitTopology: continuous canonical removal with finite inertia and p-power open normal quotients | Rank-one de Rham classification, actual local reciprocity, full Skinner–Wiles hypotheses, profinite image |
| 67 | No new lifting theorem claimed | Skinner–Wiles theorem and arithmetic automorphy |
| 68 | ResidualFrobeniusDensity: common coefficients and dense conjugacy classes give characteristic polynomial agreement | Arithmetic density, actual compatible systems, Brauer–Nesbitt isomorphism |
| 69–70 | ResidualFrobeniusDensity: actual matrix square trace, quadratic twist and split/inert formula | GPRV normalization, arithmetic Frobenius identification and actual Hilbert modularity theorem |

Runs #88–92 failed in the initial Raynaud torsion/descent code. Subsequent
patches correct the negation API, coercions, namespace and explicit
quotient-surjectivity arguments. Runs #93 onward test the expanded
batch. All new declarations are candidates until strict CI succeeds.
No new nonstandard axioms or sorry placeholders were inserted into the
source. Compiler-generated sorryAx in failing logs is not accepted.
No change to LaTeX, existing theorem statements, or main.


## Parallel development: Modules 71–100

The next batch starts with three concrete constructions. Run #105 compiled the submitted components of Modules 54–64 and 68–70; the only failing target was PrincipalUnitTopology (Module 65). Run #106 moved that diagnostic to the topology of the image subgroup. Commit 15898da specifies the canonical induced topology, with no new topological hypothesis. The last fully certified baseline remains Run #87 (1849 declarations, zero rejected).

| Module | Candidate contribution | Remaining obligations |
|---|---|---|
| 71 | RationalCuspArithmetic: actual additive Cech differential of the two coordinate charts, its coordinate formula, image criterion, and quotient | Laurent band calculation, linear structure and comparison to actual sheaf cohomology |
| 72–74 | No new completed proof claimed | Affine acyclicity, genus comparison and geometric integrality/connectedness |
| 75–85 | Existing projector, transfer and cluster algebra are prerequisites | Jacobians, polarizations, Neron models, geometric DDMM, cusp toricity, toric abelian subquotients |
| 86 | No analytic uniformization claimed | Geometric Raynaud uniformization |
| 87 | RaynaudTorsionAlgebra: actual groups of compatible families; injectivity and exactness; surjectivity by recursively lifting along surjective kernel transitions | Arithmetic/geometric instantiation |
| 88 | RaynaudTorsionAlgebra: torsion and period transitions, boundary compatibility, short exact sequence of integral inverse limits under explicit uniformization and divisibility inputs | Actual geometric Tate modules, Z_p-module structure, rationalization and Galois equivariance |
| 89–93 | Existing finite-image character and rank-one algebra are prerequisites | Geometric real multiplication, labelled scalar extension and p-adic Hodge comparison |
| 94–100 | Existing residual and Frobenius algebra are prerequisites | Actual compatible systems, arithmetic GPRV comparison, Skinner–Wiles and final automorphy |

Runs #107–110 test the new code and the Module 65 repair. No candidate is certified until compilation, strict audit and manuscript correspondence are checked. No new sorry, custom axioms, or changes to existing mathematical statements or LaTeX; main is untouched.
