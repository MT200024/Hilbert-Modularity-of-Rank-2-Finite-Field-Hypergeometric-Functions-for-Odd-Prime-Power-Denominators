# Manuscript fidelity register — initial review

## Frozen sources and scope

- Authoritative manuscript: original November 24, 2026 LaTeX upload, Pasted text.txt, version 1, file ID file_00000000c908822f96b7172b66e7e522, 188853 bytes, 4634 lines. Do not substitute a previous manuscript.
- Baseline verified Lean commit: 4dd8229891ea156a65111296f4241107df7f350e (Run 123). 2044 audited declarations, 0 rejected; strict audit and regression tests passed.
- Module 74 candidate commit: 3f44f4d2b1c316ea42ea95da506a39d451b90b8f (Run 124 still in progress at last check during this review).
- Scope: initial statement-by-statement review for Modules 1–74, with all manuscript statements registered to prevent omissions. Later modules mentioned only as supporting dependencies, not as certification.
- This register is not a proof certificate for the whole manuscript. The audited declarations include auxiliary/generated declarations and are not a count of manuscript theorems.
- Status meanings: **Component correspondence checked** = particular mathematical components examined, not the complete statement; **Partial** = reviewed support with outstanding obligations; **Not reviewed** = no judgment yet. Full correspondence requires all hypotheses, conclusions, actual mathematical objects, normalization, dependency closure and Lean audit evidence.

## Statement inventory

56 explicit theorem/lemma/proposition/corollary/definition/claim environments, found by scanning the original LaTeX source. Counts: theorem: 16; lemma: 22; proposition: 12; definition: 3; corollary: 3. This does not include unnumbered arguments or remarks; those must also be reviewed when a statement relies on them.

| # | LaTeX line | Kind | Label | Initial status | Lean correspondence | Outstanding checks |
|---:|---:|---|---|---|---|---|
| 1 | 215 | theorem | `thm:intro-finitefield` | Not reviewed | — | No statement-level certification assigned. |
| 2 | 275 | theorem | `thm:intro-residual` | Not reviewed | — | No statement-level certification assigned. |
| 3 | 375 | lemma | `lem:cyclotomic-local-facts` | Component correspondence checked | Module40.cyclotomic_unramified_away, cyclotomic_ramification_totient, Module45.real_unique_prime, Module46.real_padic_completion_degree, Module23.field_normalized_root, Module16.reduction_preserves_order, reduction_order_divides_card, reduction_at_p | Ramification and exact local degree match. Normalized valuation and reduction have direct algebraic counterparts; verify transport to arbitrary extension roots and actual residue maps, including all quantifiers. |
| 4 | 534 | lemma | `lem:GPRV-applicability` | Not reviewed | — | No statement-level certification assigned. |
| 5 | 607 | proposition | `prop:normalization` | Not reviewed | — | No statement-level certification assigned. |
| 6 | 678 | definition | `def:DO` | Not reviewed | — | No statement-level certification assigned. |
| 7 | 727 | theorem | `thm:input-gprv` | Not reviewed | — | No statement-level certification assigned. |
| 8 | 807 | lemma | `lem:GPRV-frob-convention` | Not reviewed | — | No statement-level certification assigned. |
| 9 | 844 | definition | `def:input-clusters` | Not reviewed | — | No statement-level certification assigned. |
| 10 | 860 | theorem | `thm:input-ddmm` | Not reviewed | — | No statement-level certification assigned. |
| 11 | 901 | theorem | `thm:input-raynaud` | Not reviewed | — | No statement-level certification assigned. |
| 12 | 929 | theorem | `thm:input-hilbert-galois` | Not reviewed | — | No statement-level certification assigned. |
| 13 | 993 | theorem | `thm:input-cft` | Not reviewed | — | No statement-level certification assigned. |
| 14 | 1084 | proposition | `prop:euler` | Not reviewed | — | No statement-level certification assigned. |
| 15 | 1148 | proposition | `prop:Dickson-quotient` | Partial | Module6A.quotient_dickson_equation; Modules48–53, 71, 73; candidate Module74 | Coordinate and chart results are support only. Actual quotient of normalized Euler curve, sheaf-cohomology genus and Jacobian/isogeny factor identification require separate completion; Module74 not yet certified at time of review. |
| 16 | 1312 | definition | `def:B` | Not reviewed | — | No statement-level certification assigned. |
| 17 | 1337 | proposition | `prop:RM-algebraic` | Not reviewed | — | No statement-level certification assigned. |
| 18 | 1439 | lemma | `lem:labelled-graph` | Not reviewed | — | No statement-level certification assigned. |
| 19 | 1509 | lemma | `lem:B-irreducible` | Partial | Module63.irreducible_of_restriction, irreducible_of_scalar_twist | These are ordinary irreducibility transfer lemmas with irreducibility input. Manuscript proves absolute irreducibility of actual labelled H1 factors via purity, de Rham and rank-one global classification. Neither the input nor the geometric identification is supplied by these transfer lemmas. |
| 20 | 1554 | lemma | `lem:Euler-trace-direct` | Not reviewed | — | No statement-level certification assigned. |
| 21 | 1686 | lemma | `lem:odd-N-correction` | Not reviewed | — | No statement-level certification assigned. |
| 22 | 1708 | proposition | `prop:B-GPRV` | Not reviewed | — | No statement-level certification assigned. |
| 23 | 1847 | lemma | `lem:B-det` | Not reviewed | — | No statement-level certification assigned. |
| 24 | 1913 | proposition | `prop:direct-residual` | Not reviewed | — | No statement-level certification assigned. |
| 25 | 2019 | lemma | `lem:ratio-field` | Partial | Module15.prime_power_ratio_field; Module46.real_padic_completion_degree, full_padic_completion_degree; Module62.ratio_local_and_odd | Field generation matches. The latter theorem assumes a nontrivial element of D; establish that element from actual local cyclotomic Galois restriction and identify the mod-p character. Check all global and local character assertions. |
| 26 | 2077 | lemma | `lem:center-bounds` | Not reviewed | — | No statement-level certification assigned. |
| 27 | 2123 | lemma | `lem:quadratic-coeff` | Not reviewed | — | No statement-level certification assigned. |
| 28 | 2170 | proposition | `prop:twin-splitting-zero` | Not reviewed | — | No statement-level certification assigned. |
| 29 | 2254 | lemma | `lem:pair-cluster-parity` | Component correspondence checked | Module34.Pairing, IsCluster, IsChild, odd_children_bound | Closed-disc clusters and maximal proper children correspond. Multiplicative valuation inequalities reverse additive depth inequalities; involutive mate map expresses the twin partition and at most two fixed points. Check construction of mate map from arbitrary manuscript partition and value group transport. |
| 30 | 2279 | theorem | `thm:deep-toric` | Partial | Module34.odd_children_bound; Module54.even_degree_rank_criterion | Combinatorial odd-child bound and numerical rank criterion do not construct a Jacobian or prove the geometric DDMM input or isogeny-factor conclusion. Check cusp-specific instantiation separately. |
| 31 | 2378 | lemma | `lem:ternary-centers` | Not reviewed | — | No statement-level certification assigned. |
| 32 | 2447 | proposition | `prop:ternary-twins` | Not reviewed | — | No statement-level certification assigned. |
| 33 | 2557 | theorem | `thm:ternary-toric` | Not reviewed | — | No statement-level certification assigned. |
| 34 | 2589 | lemma | `lem:toric-factor` | Certified relative to literature (frozen Run 483) | `PaperIIClean.Manuscript.ToricFactor.Focus34.lemma34_certification_candidate` | Full rank argument and further splitting via actual local extension and Neron identity-component base change, relative to nine explicit literature inputs and geometric data; see FOCUS_LEMMA_34.md. Proof revision `043845cad6560f4d4302d9fe5155f15740daa299`; strict audit PASS. Not unconditional. |
| 35 | 2621 | corollary | `cor:B-toric` | Not reviewed | — | No statement-level certification assigned. |
| 36 | 2667 | lemma | `lem:Raynaud-descent` | Partial | Module13, Module57.descendedOperator, descended_commute, descended_trivial_on_H; Module87–88 | Abstract equivariance and inverse-limit constructions do not instantiate the actual Tate module/toric filtration, finite Galois extension or K_N endomorphisms. |
| 37 | 2703 | lemma | `lem:Y-rankone` | Partial | Module53.RaynaudDimension.period_rank_one_of_dimensions; Module58.period_line_equivalence, period_scalar_unique | Tower dimension step is proved with equality of dimensions and positive field degree assumed. Need actual period lattice dimension, unital field action and scalar extension of labelled quotients. |
| 38 | 2738 | lemma | `lem:Y-HT0` | Partial | Module59.period_character_finite | Finite image proved when action factors through finite quotient; actual factorization, inertia restriction, de Rham comparison and labelled weights remain to be instantiated/proved. |
| 39 | 2758 | proposition | `prop:DO` | Not reviewed | — | No statement-level certification assigned. |
| 40 | 2789 | corollary | `cor:deep-DO` | Not reviewed | — | No statement-level certification assigned. |
| 41 | 2812 | theorem | `thm:SWquoted` | Not reviewed | — | No statement-level certification assigned. |
| 42 | 2848 | lemma | `lem:local-weightzero` | Not reviewed | — | No statement-level certification assigned. |
| 43 | 2865 | lemma | `lem:pro-p-removal` | Partial | Module65.ordinary_character_removal; Module22.character_range_quotient_card; Module21.canonical_removal_finite_inertia | Correction, continuity, principal units, finite inertia, closed image and p-power open normal quotients are proved in an abstract complete local ring context. Need actual O_E and decomposition/inertia instantiation, profiniteness and identification with the global Teichmuller lift; finite quotient criterion alone is not a construction of the profinite quotient. |
| 44 | 2894 | lemma | `lem:lattice-ordinary-ordering` | Not reviewed | — | No statement-level certification assigned. |
| 45 | 2936 | proposition | `prop:SWcheck` | Not reviewed | — | No statement-level certification assigned. |
| 46 | 3009 | corollary | `cor:V-auto` | Not reviewed | — | No statement-level certification assigned. |
| 47 | 3065 | lemma | `lem:promotion` | Partial | Module68.promoted_charpoly_on_group | Proves characteristic polynomial equality on a group using assumed density and coefficient compatibility; does not establish Chebotarev density for these Frobenius classes or the semisimple representation isomorphism. |
| 48 | 3092 | proposition | `prop:full-auto` | Not reviewed | — | No statement-level certification assigned. |
| 49 | 3436 | theorem | `thm:input-hensel` | Not reviewed | — | No statement-level certification assigned. |
| 50 | 3442 | theorem | `thm:input-newton` | Not reviewed | — | No statement-level certification assigned. |
| 51 | 3448 | theorem | `thm:input-CBN` | Not reviewed | — | No statement-level certification assigned. |
| 52 | 3468 | lemma | `lem:input-index-two` | Not reviewed | — | No statement-level certification assigned. |
| 53 | 3513 | theorem | `thm:input-poincare-toric` | Not reviewed | — | No statement-level certification assigned. |
| 54 | 3522 | theorem | `thm:input-rankone-derham` | Not reviewed | — | No statement-level certification assigned. |
| 55 | 3537 | theorem | `thm:input-rankone-global` | Not reviewed | — | No statement-level certification assigned. |
| 56 | 3608 | proposition | `prop:terminal-strict-audit` | Not reviewed | — | No statement-level certification assigned. |

## Priority follow-up

1. Complete the local cyclotomic and cluster matching, including transport and instantiation.
2. Audit every manuscript statement against its full source and Lean declarations at a frozen commit, recording exact hypotheses and conclusions and dependencies.
3. Finish the actual two-chart additive Cech quotient and compare it with derived sheaf cohomology; do not equate an abstract middle-coefficient count with geometric genus.
4. Keep the geometric DDMM, Jacobian, Neron, Raynaud, Hodge-theoretic and automorphic inputs distinct from proved algebraic components.
5. For external theorems, record the exact source, assumptions, whether imported formally or still an explicit hypothesis, and the justification for each application.
6. Re-run the strict axiom and regression audit at the final reviewed commit. Do not merge main or change manuscript statements without approval.

Initial review: 11 statement entries examined, 45 not yet reviewed. No statement is marked fully certified by this initial review.


Run #125: Module74 compilation failed on notation field projections and the Laurent exponent normalization; candidate repair preserves all statements. Strict audit and regression checks were skipped. No additional manuscript correspondence is certified; derived sheaf cohomology and geometric genus remain open.

## Statement-driven batch 1

All 56 manuscript labels remain the primary completion targets. Supporting modules are retained. A statement must have a faithful Lean conclusion and all necessary inputs accounted for before certification. The following new declarations are candidates, not certified until their own compilation and strict audit pass.

| Manuscript label | Candidate statement-level declaration | Remaining gap |
|---|---|---|
| lem:cyclotomic-local-facts | PaperIIClean.Manuscript.CyclotomicLocalFacts.unique_primes_and_local_degrees | Add away-prime, arbitrary primitive-root valuation and actual residue reduction clauses. |
| lem:GPRV-applicability | PaperIIClean.Manuscript.GPRVApplicability.arithmetic_and_fixed_field | Link denominator criterion to GPRV (Irr), and identify the unit stabilizer with the Galois subgroup; the existing Parameters interface includes specialization hypotheses not needed for the datum alone. |
| lem:pair-cluster-parity | PaperIIClean.Manuscript.PairClusterParity.pair_cluster_parity | Verify equivalence of arbitrary separated twin/singleton partition with the partner involution, and valuation convention. |
| lem:promotion | PaperIIClean.Manuscript.Promotion.promotion_from_external_inputs | Explicit Chebotarev density and Brauer–Nesbitt implication for the target action; instantiate with actual semisimple compatible systems, including the source isomorphism and common coefficient polynomials. |

Code commits: c2b606c, 3f612a5, f77d7e7, 813d9ac. No new axiom or proof placeholder introduced.

### External-input policy

Published theorems (e.g. manuscript thm:input-gprv, thm:input-ddmm, thm:input-raynaud, thm:input-hilbert-galois, thm:input-cft, thm:SWquoted, thm:input-hensel, thm:input-newton, thm:input-CBN, lem:input-index-two, thm:input-poincare-toric, thm:input-rankone-derham, thm:input-rankone-global) are individually tracked by the original labels above. Prefer exact already-formalized library theorems; otherwise express the required mathematical result as an explicit proposition/hypothesis on the actual objects, prove its applicability, and record the literature reference and unproved dependency. An assumed input is not an independently proved Lean theorem. Do not replace a missing mathematical construction by a boolean, arbitrary proposition, or assumed final conclusion. The two external inputs in the promotion candidate are the density statement and the precise characteristic-polynomial-to-intertwiner implication; the actual Galois and semisimplicity instantiation remains open.

For every future statement, record: full manuscript statement and proof dependency mapping, actual Lean declaration, mathematical correspondence, external hypothesis list, exact verification commit and audit result, remaining gaps. Report progress by the 56 manuscript entries, separately from auxiliary declaration counts.

## Verified baseline and focused fidelity batch 2

Run 133, commit 375cd10b3bb9a088ead5f7bd75def7ee82bd62a0: build successful (8986 jobs), strict audit 2063 declarations, zero rejected, regression tests passed. All four batch-1 declarations and Module 74 passed. This does not by itself certify full manuscript statements.

Only the four selected manuscript lemmas are targeted in this batch.

| Label | New candidate | Fidelity assessment and remaining obligation |
|---|---|---|
| lem:cyclotomic-local-facts | Manuscript.CyclotomicLocalFacts.away_prime_ramification_and_reduction | Uses actual ring-of-integers ideal quotient and primitive root; adds unramifiedness and residue cardinality divisibility. Existing Module24.normalized_root_any_field supplies the valuation formula for arbitrary roots in discretely valued fields. Need final transport to the manuscript valuation on algebraic closure and actual at-p residue-map instantiation. |
| lem:GPRV-applicability | Manuscript.GPRVApplicability.labelled_euler_nonpower, labelled_euler_irreducible, generic_labelled_euler_irreducible | Adds the genuine m-labelled normalized Euler equation over the algebraic closure of Q(z), not only the m=1 equation. Checked published GPRV Definition 8.2, Remark 8.3, Definition 8.4 and Lemma 8.5 (https://arxiv.org/html/2603.17978v1). Still need explicit equivalence to the original GPRV curve and identify the arithmetic stabilizer through the Galois equivalence, with no extra specialization hypothesis. |
| lem:pair-cluster-parity | Manuscript.PairClusterParity.pair_cluster_parity_of_partition | Constructs the mate involution from the separated block labels with fibers of size at most two and at most two singleton roots. Counts all maximal proper children. This directly models the manuscript partition; final review of valuation conventions and verification pending. |
| lem:promotion | Manuscript.Promotion.promotion_from_source_isomorphism | Derives equality of the source Frobenius polynomials from simultaneous conjugacy by an invertible matrix, rather than assuming equality. Chebotarev density and Brauer–Nesbitt remain explicit inputs. The actual Galois compatible-system construction, semisimplicity and external-input instantiation at all coefficient primes remain open. |

Code commits: eba8eb7, 1989882, 9e1dd12, 1142857, 6d96fa3. All new declarations are pending verification; existing statements unchanged. No full manuscript lemma is newly certified in this batch before compilation and fidelity review.

## Focused fidelity batch 3

Run 139 (4f643756edbe309d6432e49bbde5472da9a0f8ad) was still compiling at the time of this update. The last completed successful strict audit remains Run 133.

New candidates, restricted to the same four manuscript lemmas:

- **lem:cyclotomic-local-facts**: Manuscript.CyclotomicLocalFacts.reduction_at_prime_above_p (70139bc). Construct characteristic p for the actual quotient of the ring of integers at a maximal ideal lying over (p), and prove that every integral p-power root of unity reduces to 1. This removes the arbitrary residue-map assumption; transport of the normalized valuation to the chosen algebraic closure remains outstanding.
- **lem:GPRV-applicability**: Manuscript.GPRVApplicability.inversion_galois_coordinate and galois_stabilizer_iff (4a831e6). Identify inversion with -1 under Mathlib's actual cyclotomic Galois equivalence and identify the inverse image of the arithmetic stabilizer. These results do not depend on the specialization parameter. Rechecked GPRV Definition 8.2, Remark 8.3, Definition 8.4 and Lemma 8.5 against https://arxiv.org/html/2603.17978v1. The remaining original Euler-equation comparison and full datum-level assembly must still be verified.
- **lem:pair-cluster-parity**: partition-to-mate candidate from batch 2 remains pending. No second unrelated abstraction introduced.
- **lem:promotion**: source-isomorphism candidate from batch 2 remains pending. No assumption of the final conclusion introduced; actual compatible-system instantiation and precise external theorem hypotheses remain to be checked.

No new full manuscript certification is claimed. The existing Lean theorem statements, manuscript and main branch are unchanged.

## Focused fidelity batch 4

Run 139 compiled the partition-based parity proof, the source-isomorphism promotion proof, the away-prime reduction proof, and both labelled Euler nonpower and irreducibility declarations with only propext, Classical.choice and Quot.sound. The generic Euler declaration failed because Parameters was not imported, and the global strict audit was skipped. Run 133 remains the last confirmed full strict audit at this point.

- **lem:pair-cluster-parity**: manuscript correspondence checked for Manuscript.PairClusterParity.pair_cluster_parity_of_partition. The block labels encode an arbitrary finite partition (assign the same label to the members of a block). Each occupied fiber is nonempty and of size at most two, so every fiber is a singleton or a twin. The number of singleton roots equals the number of singleton blocks. The inequalities on distinct elements within a block and between blocks are the manuscript inequalities after reversing the additive valuation convention. Module34.IsCluster represents nonempty closed-disc intersections and Module34.IsChild maximal proper subclusters; Module41.allChildren enumerates all such children. The proof constructs the partner involution, and establishes the exact bound. No extra substantive mathematical assumptions are imposed. This is a faithful independent proof in the general valued-field formulation; individual kernel compilation and standard-axiom report passed in Run 139. Full certification on the current branch is pending the global strict audit.
- **lem:cyclotomic-local-facts**: commit 2d52b83 adds RationalValuation.root_unity_normalized_value and its supporting proof of the cyclotomic product for arbitrary rational-valued valuations with -log(w(p))=1. This directly covers a normalized p-adic valuation on an algebraic closure when represented in the rational multiplicative value group, rather than requiring discreteness. Existence/identification of the chosen valuation model and full assembly of clauses require final review. Earlier away-prime residue-order proof compiled in Run 139; at-p reduction still awaits verification.
- **lem:GPRV-applicability**: commit 6215354 repairs the missing Parameters import. Commit 21684f5 proves the irreducibility of the actual GPRV binomial with exponents (m,N-m,N+m,0), using the D=0 representative of D=-N permitted by GPRV Remark 8.3. Its x-adic order is m, prime to p. Commit 69fd5aa adds the actual subgroup with membership exactly corresponding to the arithmetic parameter stabilizer and the fixed-field identity. Commit 90ad602 assembles the arithmetic, generic binomial irreducibility and subgroup fixed field in gprv_applicability_assembled. GPRV Definition 8.2, Remark 8.3, Definition 8.4, Lemma 8.5 and Theorem 9.2 checked against https://arxiv.org/html/2603.17978v1. The binomial-to-geometric-curve interpretation uses the GPRV Euler model and its permitted exponent representatives; check that interface explicitly. Parameters includes a specialization parameter, unused in these conclusions, and may be instantiated with xi=2. Compilation and final fidelity audit are outstanding. The actual external descent theorem is not asserted as proved.
- **lem:promotion**: commit 782114f adds compatible_representations_promotion with actual source and target Mathlib Representation objects, a source linear intertwiner, both common coefficient polynomial maps, target continuity and invariant-complement semisimplicity, the density of conjugacy classes of the common good primes and a general explicit CBN input on pairs of representations and dense sets. Proves the comparison at an arbitrary target place. Does not assume the final conclusion for the given representations; applies the general external theorem. Final verification of the interface with the actual number-field Galois systems, finite exceptional-set selection and exact external theorem applicability remains necessary.

All new code is pending compilation and a strict global audit. No manuscript text, preexisting theorem statements, or main branch changed. Do not advance to other manuscript statements before these four are certified.

## Successful baseline 151 and statement-driven batch 5

Run 151 (d58c2ff51409b4a00f0903d86bfdcd8e08a99464) completed successfully: 8986 build jobs, 2104 audited declarations, zero rejected, full strict audit and regression checks passed. The previously failing GPRV valuation and promotion extensionality were repaired by 19df7b1 and d58c2ff. All four priority lemma supporting declarations, including the rational valuation, GPRV assembly and actual representation comparison, compiled at this baseline.

**Certification at the frozen Run 151 commit:** lem:pair-cluster-parity, independently verified in its general valued-field partition formulation by Manuscript.PairClusterParity.pair_cluster_parity_of_partition. The detailed correspondence is in batch 4 above; the required complete audit has now passed. No external mathematical theorem hypothesis is needed. The finite partition can be labelled by its blocks, and the multiplicative convention reverses the additive depth inequalities. The theorem covers all closed-disc clusters and all maximal proper children. This is one full manuscript lemma certified at the frozen baseline, not a claim about the still-unverified new branch head.

The other three priority lemmas have passed compilation and the strict audit, but their remaining model/interface checks in batch 4 are retained. In particular, promotion is a deduction relative to the general external CBN comparison and density input, not an independent proof of those external results.

The user authorized development of the remaining statements in parallel. The next batch covers the following six manuscript labels. Existing declarations are reused and the actual formulas are assembled at statement level; new candidates are not marked certified before their own verification and fidelity review.

| Label | New declaration(s) | Scope and unresolved obligation |
|---|---|---|
| lem:ratio-field | Manuscript.RatioField.ratio_field_and_two_values | Global field generation, primitive p-th root, exactly two distinct possible actions of the actual real-field fixing subgroup, and existence of inversion. Absolute Galois and local decomposition-group restriction onto this quotient and mod-p character identification remain to be checked. |
| lem:center-bounds | Manuscript.CyclotomicCentres.center_bounds | Simultaneous exact offset and distance identities and bounds for both signs, half-range indices. Ordered indices suffice by symmetry. Discrete normalized valuations; transport to the chosen algebraic-closure valuation remains. |
| lem:quadratic-coeff | Manuscript.CyclotomicCentres.quadratic_coeff | Both signs, arbitrary complementary factors of the actual Dickson polynomial, exact normalized coefficient formula. Final transport and fidelity check remain. |
| lem:ternary-centers | Manuscript.CyclotomicCentres.ternary_centers | Positivity, bound, unique order-three centre and 2/3 separation for both signs. Exact distance identity and coefficient formula are the preceding two declarations specialized at p=3; review complete conjunction and valuation transport. |
| prop:twin-splitting-zero | Module32.manuscript_cusp_depths, manuscript_deep_cusp_depths | Actual completed root family, no square-scale existence hypothesis, displacement and pair depths, simple-root depth expressed using original rational parameter. Exhaustiveness, injectivity and separation are fields of CuspRootFamily. Need transport to prescribed algebraic closure and final explicit polynomial/sign correspondence. |
| prop:ternary-twins | Module32.manuscript_cusp_depths with p=3 and existing completed_ternary_twins/completed_ternary_cluster_bound | Exact rational parameter depth formula at either cusp. Fixed branch point and cross-block claims supported by existing verified modules; full proposition-level assembly and transport remain. |

New code commits: 9634076 (centre and coefficient formulas), 11be9a2 (cusp depth formulas), 1499712 (ratio-field finite action). The five new reviewed labels are center-bounds, quadratic-coeff, ternary-centers, twin-splitting-zero and ternary-twins; ratio-field was previously reviewed. New candidates await compilation and audit. Preserve original manuscript and existing theorem statements; main remains unchanged.

## Statement-driven batch 6

Run 155 failed on the ratio-field local notation A.fixingSubgroup, with a consequent missing declaration. The strict audit was skipped. Commit 7dbe674 parenthesizes the notation before projection. The last completed passing baseline is Run 151 (2104 audited declarations, zero rejected). No additional certification is inferred from Run 155.

Independent additional manuscript work:
- lem:odd-N-correction: Manuscript.OddCorrection.odd_double_root_identity, odd_double_cyclotomic_field, correction_exponent, jacobi_character_trivial (e1a49d4, 286d87c). Proves the root identity and actual intermediate-field equality and exact correction exponent. The Jacobi character is proved trivial given continuous trivial values on a dense set; the GPRV evaluation and Chebotarev inputs and actual character construction remain to be instantiated.
- lem:labelled-graph: Manuscript.LabelledGraph.labelled_graph_chain (658940a). Both arrows constructed as linear equivalences, with exact pullback/projection and equivariance on actual Representation objects. Geometric cohomology, primitive projectors and transfer identities for the actual curves remain explicit dependencies.
- lem:Y-rankone and lem:Y-HT0: Manuscript.RaynaudPeriod.period_rank_one_and_character (3dddccc). Derives rank one by the actual scalar tower and produces a unit-valued character with finite image from the finite-quotient action. Geometric period dimension, scalar action, finite quotient, and Hodge–Tate comparison remain unresolved as in initial review. This is not a proof of the full Hodge–Tate statement.

All new declarations await Lean compilation and strict audit. No change to existing mathematical statements, LaTeX or main. Remaining work includes lem:B-det, lem:lattice-ordinary-ordering, lem:pro-p-removal, prop:direct-residual and the other unreviewed manuscript statements. No full additional certification claimed.

## Statement-driven batch 7

Run 161 failed because the new Raynaud period file lacked the Representation import; the dependent errors are not separate mathematical failures. Commit 49cb8e5 imports Mathlib.RepresentationTheory.Basic. The labelled graph and odd correction declarations individually compiled in Run 161 with only the permitted standard axioms. Run 162 on the repair is still compiling at the time of this register update. Last passing full audit: Run 151 (2104 declarations, zero rejected); independently certified manuscript statement: lem:pair-cluster-parity at the frozen Run 151 commit.

Eight selected statements have received further development:
| Manuscript label | Declaration / commit | Proved component and outstanding dependency |
|---|---|---|
| lem:B-det | Manuscript.BDet.determinant_dual_and_odd (029bfde) | Candidate coordinate proof of determinant from actual nondegenerate alternating bilinear form with specified multiplier, inverse determinant and oddness. Must establish actual polarized abelian variety, self-adjoint primitive projector, restriction of Weil pairing, and cyclotomic multiplier on labelled Tate modules. |
| prop:RM-algebraic | Manuscript.RealMultiplication.symmetric_deck_commutes, quotient_correspondence_unique (be7c9c4) | Candidate quotient correspondence derived from deck inversion and transfer identities. Actual Jacobian correspondence, descent, primitive idempotent identification and minimal polynomial/field isomorphism remain. |
| lem:lattice-ordinary-ordering | Manuscript.LatticeOrdering.image_finite, reduced_rank_one_quotient, residual_ordering_from_integral_quotient (c941263) | Candidate finite image module, split exact reduction for free rank-one target, and unique residual ordering in triangular coordinates. Need arithmetic lattice, image freeness and spanning over DVR, and actual residual composition series/basis. |
| prop:direct-residual | Manuscript.DirectResidual.residual_decomposition_from_euler (88d2c9f) | Candidate actual rank-two Representation decomposition from reduced Euler sums at dense good Frobenius classes and determinant/semisimplicity. Need actual geometric residual representation/lattice, trace comparison, finite exceptional sets, density and cyclotomic character identification; dual comparison remains. |
| lem:local-weightzero | Manuscript.LocalWeightZero.inertia_finite_of_reciprocity (2329180) | Candidate compact unit-group deduction from zero labelled exponents on an open normal subgroup and equality of character images via reciprocity. Exact local de Rham classification and finite-order factor removal on an open subgroup must be instantiated. |
| lem:pro-p-removal | Manuscript.ProPRemoval.global_lift_removal, local_congruence_quotient_card (f1ab7d2) | Candidate global Teichmuller character restriction, finite inertia, congruence to one, and actual finite p-power quotient groups of local character. Need topology/inverse-limit cofinality, coefficient-ring and local group instantiation. |
| lem:toric-factor | Manuscript.ToricFactor.subquotient_totally_toric (1f5041d) | Candidate vanishing of abelian special-fibre dimensions from rank identities. This is a numerical deduction, not geometric toric reduction; external Poincare, semistable reduction, isogeny invariance and splitting inputs remain. |
| lem:Euler-trace-direct | Manuscript.EulerTrace.euler_sum_from_fixed_point_weights, branch_projector_weight (f6308ae) | Candidate weighted fibre-count deduction and zero extension of the integral sum. Need geometric counts, actual character orthogonality and trace formula, H0/H2 cancellation, Fourier inversion and Gauss/Jacobi comparison. |

All new declarations await compilation and strict audit. These eight include one previously reviewed label (pro-p-removal), so 26 of 56 statements have received development or initial review. This is not a count of complete proofs. No changes to LaTeX, existing theorem statements, or main.

## Statement-driven batch 8

Run 162 (49cb8e5) was the last successful full audit: 8986 build jobs, 2135 audited declarations, 0 rejected, regression tests passed. Runs 171–174 exposed successive compilation errors in the new batch 7; repairs a4216e8, 1ee77e0, d80da44 and ed5da69 addressed the finite lattice image, determinant and residual polynomial deductions. Run 174 failed in TeichmullerCharacter on elaboration of the global lift and quotient. Commit 1a54dc6 adds explicit group and codomain types. No full audit of batch 7 has yet passed.

New statement-level components, compared against the authoritative manuscript:
| Manuscript label | Candidate declaration / commit | Mathematical scope and remaining obligation |
|---|---|---|
| prop:normalization | Manuscript.Normalization.change_generator, change_generator_opposite (4bf7d05) | Actual finite Gauss-expression reindexing on ZMod (q-1) by a unit swapping the two top exponents. Need the character-generator existence and congruence calculation, identification of both published sums and geometric GPRV comparison. |
| prop:euler | Manuscript.EulerCover.deck_transitive_unique (40e4b13) | Unique transitivity of Nth-root multiplication on nonempty nonzero Kummer fibres for positive N. Actual curve normalization, ramification, deck group as automorphisms of curve/function field, and cohomological rank and parameter identification remain. |
| def:input-clusters | Manuscript.ClusterDefinition.depthRadius_le_iff, uberEven_iff_children (da50cf6) | Multiplicative depth radius of finite distinct pairs, twin and ubereven definitions on actual cluster/child predicate. Need transport to the manuscript's normalized algebraic closure, root-set instantiation and numerical additive depth correspondence. |
| thm:intro-finitefield | Manuscript.IntroFiniteField.split_inert_eigenvalue_formula (0b1b71a) | Trace part: derive eigenvalue sum and product from the actual factored matrix characteristic polynomial, prove split/inert equalities conditional on Frobenius restriction and finite-field trace comparison. Automorphy and all-place system comparison remain. |
| thm:intro-residual | Manuscript.IntroResidual.quadratic_twist_residual_equivalence (0b1b71a) | Actual intertwiner for the quadratic twist of the split trivial/sign rank-two representation. Need arithmetic residual lattice/system comparison and classification of descents, cyclotomic character identification and local ordering. |

Five additional manuscript labels have been initially developed: coverage 31 of 56, consisting of 1 independently certified (frozen Run 151), 26 active, 4 other partially reviewed, 13 external inputs, 12 pending. This count measures review and development coverage, not completed proofs. All new code awaits compilation, strict audit and further fidelity review. Existing theorem statements, LaTeX and main unchanged.

## Statement-driven batch 9

The previously prepared candidate module was submitted to the draft development branch as `PaperIIClean/Batch9Candidates.lean` (initial commit 022bf86; proof review correction e4917f7). The root import inventory was updated in 1666a37. Existing mathematical declarations and the authoritative LaTeX remain untouched. Run 180 failed in the generator-change inverse maps and residual twist equivalence; repairs 60c5d06 and 42c8225 were submitted before this batch. Compilation and strict audit of the combined source are pending.

All names below are under `PaperIIClean.Manuscript.Batch9`.

| Manuscript label | Candidate declarations | Scope and unresolved obligations |
|---|---|---|
| lem:GPRV-frob-convention | inverse_cyclotomic_on_geometric, point_count_trace | Algebraic inversion of the cyclotomic character and trace-formula arithmetic; identify geometric Frobenius on etale cohomology and prove the actual fixed-point formula. |
| thm:ternary-toric | ternary_genus_threshold, ternary_branch_and_genus | Completed branch-root cluster bound and numerical genus threshold; actual geometric genus, separability/transport to the prescribed local curve, DDMM criterion and Jacobian/factor reduction remain. |
| def:DO | Ordinary | Surjective equivariant rank-one quotient of an actual representation with supplied labelled weights; instantiate the coefficient embedding and actual Hodge–Tate weights. |
| def:B | primitiveImage, primitive_image_invariant, primitive_image_fixed | Idempotent image on an actual module; construct the new Jacobian factor up to isogeny, primitive geometric projector, dimension and real multiplication. |
| prop:B-GPRV | common_frobenius_polynomial | Actual coordinate characteristic polynomials from equal trace and determinant; geometric comparison, compatible-system isomorphism and uniform quadratic descent exponent remain. |
| prop:DO | ordinary_from_period_line | Equivariant quotient in rank-one coordinates with zero supplied weights; geometric Raynaud sequence, Hodge–Tate comparison and coefficient scalar-extension instantiation remain. |
| prop:SWcheck | both_residual_ratios | Residual ratios under both orderings, nontriviality on a specified subgroup and odd value at a specified element; actual field and decomposition-group identification, lattice, inertia and pro-p hypotheses, continuity and absolute irreducibility remain. |
| prop:full-auto | common_polynomials_all_embeddings | Equality of common Frobenius polynomials transported through every coefficient embedding; construct automorphic twist, lifting isomorphism and all-place semisimple Galois comparison. |
| prop:terminal-strict-audit | large_prime_depth, ternary_depth | Both cusp inequalities for actual rational p-adic valuations with positive centre depth; instantiate the proved centre-depth calculations and manuscript root family. |
| cor:B-toric | both_abelian_parts_zero | Numerical vanishing of abelian parts of supplied isogeny-factor dimensions; geometric Mumford/Raynaud and Poincare reducibility and toric-rank invariance remain. |
| cor:deep-DO | two_cusp_branch_large, two_cusp_branch_ternary | Actual completed arithmetic branch bounds at either cusp; DDMM, Raynaud, weight and ordinary quotient conclusions remain. |
| cor:V-auto | parallel_weight_two_unordered | Weight-two conclusion from supplied labelled weight comparison; actual Skinner–Wiles lifting and existence of attached Hilbert eigenform remain. |

Coverage after deployment: 43 of 56 labels have received development or initial review (1 independently certified on a previously successful revision, 38 active with partial supporting results, 4 other partially reviewed, 13 external mathematical inputs). This is coverage, not full proof completion. The previous successful strict audit remains Run 162 (2135 declarations, 0 rejected) until a newer successful audit is confirmed. No placeholders or custom axioms are intentionally introduced. Candidate code has not yet been kernel-certified. The branch remains unmerged.

## External input components (batch 10)

The remaining thirteen manuscript labels are cited external theorems, not previously untouched original claims. The new module `PaperIIClean/ExternalInputComponents.lean` (d40c73b, 9805e56; imported by ba5b9f0) develops their independently accessible components and identifies the precise boundary of the external results. These are candidate proofs, pending compilation and strict audit, not formal proofs of the cited theorems. In particular, importing a result or proving an implication from a geometric hypothesis does not certify that hypothesis.

| Manuscript label | New declaration in Manuscript.ExternalInputs; existing relevant support | Unresolved external mathematical content |
|---|---|---|
| thm:input-gprv | gprv_good_specialization; Manuscript.GPRVApplicability.gprv_applicability_assembled | GPRV generic geometric criterion, sheaf specialization and trace, motivic descent and geometric quotient/new genus. |
| thm:input-ddmm | evenNonUberProper, mem_evenNonUberProper; Module41, Module42 and Manuscript.PairClusterParity | Geometric DDMM toric rank formula and equivalence of total toricity with the cluster condition, over actual local curves. |
| thm:input-raynaud | power_divisible, integral_period_sequence_of_divisibility; Module88.integral_period_sequence | Analytic uniformization of split toric abelian varieties, Tate-module identification, equivariance, rationalization and Mumford-curve reduction. |
| thm:input-hilbert-galois | scalar_twist_det, scalar_twist_charpoly; Module69 | Existence of Hilbert compatible system, Weil–Deligne and local Langlands comparison, geometric/arithmetic normalization and actual automorphic twisting. |
| thm:input-cft | character_range_pullback, finite_character_pullback; Module15.sign_character_self_inverse | Global Artin reciprocity, existence of the corresponding Hecke character, automorphic compatibility. |
| thm:SWquoted | ordinary_diagonal_factorization; Module65.ordinary_character_removal | Actual Skinner–Wiles modularity lifting theorem and application to the specified real abelian field and Galois representation. |
| thm:input-hensel | monic_hensel, monic_hensel_residue; Module30.hensel_unit_constant, lift_unique | Monic case derived using Mathlib HenselianRing.is_henselian; general nonmonic simple-root existence still to establish or import, beyond the verified special rescalings. |
| thm:input-newton | binomial_root_value, binomial_all_root_values; existing explicit cusp valuations | General Newton polygon construction and segment multiplicity theorem over an algebraic closure, not just binomial root valuation identity. |
| thm:input-CBN | charpoly_of_two_power_traces; Module19.charpoly_eq_on_dense, coordinate_charpoly_eq_iff | Chebotarev density for number fields and general Brauer–Nesbitt comparison of semisimple representations. |
| lem:input-index-two | induced_self_twist; Module15 sign-character calculations | Clifford theory and construction of the two-line model, Schur argument in the irreducible restriction case, classification of all extensions over the algebraic closure. |
| thm:input-poincare-toric | all_factors_totally_toric; Module12.toric_rank_factors | Poincare complete reducibility for abelian varieties; isogeny invariance and product additivity of geometric toric ranks. |
| thm:input-rankone-derham | finite_product_characters; Manuscript.LocalWeightZero.inertia_finite_of_reciprocity | Local de Rham classification and algebraic character expression through reciprocity, actual Hodge–Tate weights. |
| thm:input-rankone-global | finite_factor_unique_at_fixed_power | Global algebraicity, parallel exponent over totally real fields, and Frobenius absolute values. |

Status: all 56 manuscript labels are now mapped to supporting development or reviewed dependencies. Of these 43 are internal manuscript statements and 13 are external inputs. The previously established independent certification of one internal label is unchanged. This is 100% label coverage, NOT 100% formal verification. No new external mathematical theorem is certified merely by adding this module. The original LaTeX, existing declaration statements, and main are unchanged. No proof placeholders or custom axioms are introduced. All new declarations await compilation and strict axiom audit.


## Original-contribution certification policy (2026-11-30)

The user has directed that the cited mathematical theorems in published papers and arXiv preprints need not be independently formalized. The certification target is therefore the 43 internal manuscript labels, relative to precisely stated, referenced external theorems. The 13 external-input labels are excluded from the independent proof target, but all hypotheses and applications of those results must be checked against the actual objects. Use already verified Mathlib results where available. Do not add custom axioms, proof placeholders, weakened statements, or assume any original intermediate or final conclusion. Preserve the existing Lean declarations, original LaTeX and main branch. An externally relative certificate must identify all remaining literature hypotheses, and must not be described as unconditional kernel verification of those hypotheses.

### Certification batch 1: cyclotomic centres

Reopened the frozen manuscript (file_00000000c908822f96b7172b66e7e522, 4634 lines, 188853 bytes), lines 2077–2160 and 2378–2420. The existing center_bounds and quadratic_coeff declarations give the two signed offset identities, positivity and upper bounds, the distance identity for ordered indices, and the complementary factor valuation. The new declaration Manuscript.CyclotomicCentres.ternary_centers_assembled in DicksonCoefficientValuations.lean (63e8ed3) combines all clauses of lem:ternary-centers in one theorem: both signed offsets, positivity, upper bound one, the unique order-three index, exact distances for ordered pairs, the two-thirds bound, and both quadratic coefficient formulas. No external theorem hypothesis is used in this assembly. For full manuscript certification, establish transport to the specified normalized algebraic-closure valuation (the present statement has discrete value group), and verify the index and Dickson normalization conventions. All three labels remain partial until these obligations and a passing strict audit are recorded.

Run 189 exposed three implementation errors in ExternalInputComponents.lean. Repair f20afbf closes the unnamed noncomputable section and supplies the type-correct zero_le proof in both inequalities. Run 190 reported failure; job logs returned GitHub 404 BlobNotFound and step list was empty. No diagnosis of Run 190 is asserted. New verification is required at the candidate revision. The previous independently certified label lem:pair-cluster-parity remains the only recorded full certificate; no increase in the 1/43 count is claimed.



## Frozen Run 483 relative certificate — 2026-12-04

Certified **relative to documented geometric literature inputs**, not an unconditional formalization of those inputs. Source: original Nov 24 manuscript lines 2589–2617, label lem:toric-factor (#34). Lean: PaperIIClean/Focused34ToricFactor.lean, PaperIIClean.Manuscript.ToricFactor.Focus34.lemma34_certification_candidate. Frozen proof revision 043845cad6560f4d4302d9fe5155f15740daa299. Run 483: https://github.com/MT200024/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-for-Odd-Prime-Power-Denominators/actions/runs/47302632021, job 144937694559. Build: 8994 jobs; strict audit PASS; regression/self-tests PASS; 4530 project PASS rows, zero rejected project declarations. The separate positive fixture adds one PASS row, and its four intentional negative cases are correctly rejected. Final theorem audit row: theorem PASS safe propext,Classical.choice,Quot.sound. Supporting exact_kernel_iso_of_unit_iso, groupBaseChangeCompIso, torusGroupIsoOfUnitIso, splitCoordinates_of_groupIso, split_after_actual_residue_lift and lemma34_exact_relative also pass.

Final correspondence acceptance (relative scope): the source hypothesis L is represented by Field, ValuativeRel, TopologicalSpace, IsNonarchimedeanLocalField; J,B by proper smooth geometrically connected commutative group schemes with actual Krull dimensions; J's semistable reduction by RJ with SemiabelianExact (actual Neron model interface, connected identity component, smooth quotient, kernel square, finite-splitting torus), and total toricity by hJ. The abelian subquotient over L up to isogeny is represented by the closed subgroup, quotient and finite surjective isogeny in hsub. The proof takes the complement from H.poincare, then the common finite local extension from H.commonSemistability with compatible base-change diagrams. H.rankStable and H.dimIsoProduct and H.rankIsoProduct give the original rank comparison; abelian_parts_vanish derives t(B)=dim B, t(B')=dim B' and the zero abelian quotients. The group isomorphism of B's torus and identity component is derived via H.zeroDimUnit and the exact kernel (not by applying the redundant inclusion_iso_of_zero field). The finite residue splitting witness in SemiabelianExact is lifted by H.liftResidue, H.splitBaseChange and the proved groupBaseChangeCompIso and splitCoordinates_of_groupIso; H.identityBaseChange identifies the actual further special identity component. Thus the output includes both total toric semistable reduction and splitting after a further finite unramified extension.

External dependencies: the nine named fields of Lemma34LiteratureInputs, as mapped in the preceding review, plus standard geometric properties encoded in the supplied semistable-reduction and extension data (including Neron existence/mapping property, semiabelian exact sequence, finite splitting of tori, finite-extension dimension invariance and dimension formula). These are explicit typed hypotheses/data, not independently proved geometric theorems; the exact scope is the represented L-defined subquotient setting. The certificate accepts the original rank and splitting deductions relative to these established mathematical inputs. It does not assert an independently constructed Neron model or a Lean proof of all literature facts, or certification of downstream Jacobian/DDMM statements. The underlying mathematical source review and successful frozen proof replay support a relative certificate under the agreed policy. Any broader unconditional claim is excluded.

Relative manuscript count on this focused branch: 17/43 (16 proofs, one definition); lemmas 13/21; 26 statements open. Earlier 16 certificates remain at their own frozen revisions; final integration/replay is required before a whole-paper certification. Main and manuscript untouched; no merge authorized.
