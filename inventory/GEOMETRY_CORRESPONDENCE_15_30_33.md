# Manuscript correspondence audit: #15, #30, #33

Authoritative LaTeX snapshot inspected: SHA-256 a29bef634199dc6e3e606dc14c5059f854491d9de9d8a76b1f46753c502dc0e4. No manuscript modifications. This is a review, not a certificate or update to the certification counter.

## Evidence
- Geometry recovery Run 5 (47967917822), Stage 5 (147146287680): 182 explicit axiom audits passed, including actual geometric genus, affine H1 vanishing, and old-denominator morphisms. Stage 6 must finish before the gated audits qualify.
- Exact external genus comparison candidate: integration/ExternalDicksonGenusComparison.lean. The actual coefficient action is required; an additive-group isomorphism alone is not a dimension comparison.
- Pinned Stacks genus definition: StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/Basic.lean. CohomologyComparison.lean identifies it with module-valued cohomology; TopDegreeCoherentFiniteness/Scalars.lean and UniformVanishing/SheafComparisonUnconditional.lean supply the scalar/naturality bridge to the underlying abelian sheaf.
- Pinned Mordell Jacobian dimension theorem: Faltings.Jacobian.topologicalKrullDim_eq_genus.

## #15, prop:Dickson-quotient (lines 1148–1236)
The curve equation is W^2=(Z-2)(D_N(Z)+2-4xi), the genus is (N-1)/2, and the actual primitive factor B is an isogeny factor of its Jacobian. The formalized H1 genus of the constructed model is not by itself the entire proposition. Check the invariant function field of the normalized Euler curve (not just the invariant polynomial identities), exact degree and separability specialization, external Jacobian existence and dimension, and the actual primitive CRT projector image in the Jacobian. The latter remains open. Do not certify #15 solely from the genus comparison.

## #30, thm:deep-toric (lines 2279–2357) and #33, thm:ternary-toric (lines 2557–2577)
Both conclusions concern potential total toricity of the actual Jacobian AND the actual primitive factor. The first range is N=p^a, p>=5, cusp depth >=2a+1; the second is N=3^a, a>=2, cusp depth >=2a+2. Both cusps and the exclusions xi=0,1 must be retained.
- Existing root/depth/cluster arithmetic: certified supporting results; actual full input package is Module42.ddmm_actual_padic_curve_genus_prerequisites, pending complete replay.
- Actual Jacobian input package: PaperIIExternal.dickson_ddmm_jacobian_prerequisites, pending full Picard audit.
- Literature checked against DDMM, Theorem 1.9(8) (=10.3(8)), DOI 10.1007/s00208-021-02319-y: the potential total toricity criterion is the bound of two on the number of odd children in every cluster, for the specified hyperelliptic local-field setting. No semistability assumption on the original field is required for this *potential* statement.
- Remaining: identify DDMM closed-disc clusters and maximal proper children with the exact algebraic-closure valuation and root set; supply the actual hyperelliptic model and local-field specialization/base change. Apply the exact cited criterion to an actual Jacobian with a geometric Neron special-fibre reduction predicate. An arbitrary Prop called toric or a free assumption of the desired conclusion is not acceptable.
- The toricity transfer to B requires the actual primitive-factor construction and instantiation of #34's relative geometric literature inputs. The frozen relative #34 certificate cannot replace this instantiation.
- No independent formalization of the full DDMM reduction theorem has been established here. A relative certificate must list its exact literature hypotheses and scope; an unconditional certificate requires closing them.

Do not update the 17/43 register until successful strict replay and complete correspondence review. The 4 relative certificates are distinct from unconditional certificates.


## Verified evidence update — 2026-12-08 UTC

- Full geometry Run 5 (47967917822), job 147152631959, frozen revision f07b941a2166c5ca8eb75129175c3247d22847b3: success, 18364 build jobs, 184/184 explicit strict declaration audits. In particular both ddmm_actual_padic_curve_prerequisites and ddmm_actual_padic_curve_genus_prerequisites pass. This supersedes the pending Stage 6 notes above; it does not prove DDMM's reduction theorem.
- Old denominator Run 3 (47982157737), job 147193800743, revision ead17c2b689cf24b07cee8bbdb117a6f443b020d: 18366 build jobs, two strict passes. Independent checkpoint replay Run 4 (47982180036), job 147200382549, revision 0f23f225d47fa4bd6ac2bcc95152db227721f5a0: same two strict passes. Declarations: actual_old_denominator_over_base, actualOldDenominatorOver. No finite-flat degree, norm or primitive projector claim follows automatically.
- Primitive scheme image Run 2 (47983857205), job 147199373866, revision b3037cf15442294b6b4c89e7fae16aa2e285516b: 5367 build jobs, six strict passes: PaperIIExternal.PrimitiveImage.imageOver, projection, projection_inclusion, image_geometry, exists_restriction, restriction_unique. The actual scheme-theoretic image of a supplied endomorphism is integral and proper under the stated hypotheses, and commuting endomorphisms restrict uniquely. Specialization to the manuscript's cleared CRT endomorphism, group structure, smoothness, abelian variety identification and dimension remain necessary.
- All listed strict passes have exactly the allowed dependency set Classical.choice, Quot.sound, propext. These are compatibility-branch (Lean 4.36.0) evidence, not a whole-paper replay on the main toolchain.
- Actual Jacobian, relative Picard and exact genus comparison jobs remain in progress at this check. Their current detailed logs return BlobNotFound; no new proof failure can be inferred.
- Certification count unchanged: 17/43 (13 unconditional, 4 relative). No manuscript edits or new certificates.

## Run 7 and sequential Picard/genus continuation — 2026-12-08

Run 7 (48041364425), job 147391227410, revision ac60937f076229a07283babeaeb1e11ea0085a75: 14/14 strict declaration audits and fresh Lean process replay succeeded, including actual smooth projective curve, Jacobian existence, dimension equal to external genus, and group geometry. Corrected local completion audit succeeded. Artifact jacobian-merged-delta (588433983 bytes) is pinned for the next run. This is not yet independent runner replay or full manuscript certification.

- #15: the actual separable glued Dickson curve has a verified Jacobian; the external genus-to-H1 scalar-compatible comparison, invariant function field correspondence, and actual primitive factor identification still require verification.
- #16: the verified primitive scheme image is only for a supplied endomorphism. Need the actual relative degree-zero norm/pullback morphisms on the Jacobians, proven finite locally free degree of the old-denominator maps, actual CRT projector image and its abelian group/smoothness/connectedness properties, and the isogeny identification. Absolute Picard norm conditional on finiteness and rank does not discharge these obligations.
- #17: need algebraic endomorphisms on that same primitive abelian factor, the cyclotomic real-field relations and faithful field action in End^0, and base-field descent; no RM certificate claimed.

The shared workflow is the next staged continuation, using the corrected Run 7 source and checkpoint; audits 14, 21, 20 separately on a new runner. New source repairs are candidates until successful Lean verification. No changes to the manuscript, pinned toolchain, main or certification total (17/43, 13 unconditional and 4 relative).

## Shared Run 2 results — 2026-12-09 UTC (December 8 Central time)

Run 48187899407, job 147907705452, frozen revision 5e5303ddf4a8da1c742266a8cab64b8c266db5f9: successful dependency build and checkpoint publication; independent fresh-runner Jacobian replay 14/14; strict Picard audit 21/21, all using only Classical.choice, Quot.sound, propext. The absolute old-denominator norm remains conditional on the explicit finite and finite locally free rank instances; the actual degree-zero relative Picard functor is represented on every test scheme, but relative norm naturality/degree preservation and actual Jacobian projector realization are separate obligations. Genus audit printed allowed axiom sets for 18/20 declarations; the sole direct failure was the absent local Module instance for the final finrank comparison. The two downstream genus equality declarations have sorryAx in that failed attempt and are not certified. The next repair installs the previously constructed actual coefficient module explicitly in the final dimension comparison. Reuse shared checkpoint artifact 16231847775 (601425794 bytes). Manuscript register remains 17/43; #15–17 not certified.

## Shared Run 3: all geometry audits successful — 2026-12-09 UTC

Frozen revision 287d6300989f0bc303b0bf22f0fc551660caff65, run 48194211919, job 147941130497: dependency compilation, independent Jacobian replay (14/14), Jacobian–Picard (21/21), and exact Jacobian–genus (20/20) all succeeded. There are 27 distinct audited declarations. Strict axiom whitelist remains Classical.choice, Quot.sound, propext. Checkpoint artifact 16235079816 (601431290 bytes), evidence artifact 16237156226. In particular the actual Jacobian dimension equals the genus integer of the separable glued model, via the actual coefficient-linear cohomology equivalence. Independent Jacobian Run 8 also succeeded. These are frozen Lean 4.36 results, not final main-toolchain certificates.

### Stage 4 dependency review

- #15: verified actual Jacobian, conditional absolute Picard norm, relative Picard representability, exact genus; invariant function field of normalized Euler quotient and identification of actual primitive factor remain open.
- #16: next prove nonconstancy of the specified old-denominator map using its affine Dickson coordinates. Apply AlgebraicGeometry.isFinite_of_isProper_of_exists_apply_ne (StacksFrontier/AlgebraicGeometry/CurveFiniteMorphism/Basic.lean), after deriving source Noetherianity and dimension one. Prove flatness on the smooth integral target and generic field degree 2*k+1, hence finite locally free rank, not merely assume them. Then construct the determinant norm on base-changed curves, prove degree-zero preservation and naturality, and transport along the verified relative Picard representations by Yoneda. The absolute Picard norm previously audited does not supply these morphisms automatically.
- Primitive group: repaired Run 1 syntax and tensor-composition errors in PrimitiveImageSubgroup.lean. The product schematic dominance hypothesis remains explicit; it must be derived for the actual image over the coefficient field before the subgroup theorem is unconditional. Smoothness after obtaining the finite-type group structure can use AlgebraicGeometry.smooth_of_groupScheme_of_charZero (Stacks Tag 047N); prove geometric connectedness, properness and actual CRT specialization before calling the image the primitive abelian variety.
- #17: restrict the actual deck correspondence to the same CRT image and prove the real cyclotomic relations, faithfulness and descent. Existing algebraic identities alone do not supply the geometric action.

New candidate actual_old_denominator_isProper removes the properness obligation using the already proved over-base identity; its audit is pending. No manuscript edits, no new axioms, no change to certification count 17/43 (13 unconditional, 4 relative).


## Stage 4 successful audits and finiteness continuation

- Old-denominator Run 5 (48229496141, job 148050412007) and primitive subgroup Run 2 (48229496045, job 148049426456), revision c60d40cdd9ea63dbc166010a4009ea8f25608697: strict audits 3/3 and 8/8 passed. The new properness result is verified. The subgroup multiplication and closed subgroup criterion still require product schematic dominance.
- Next candidate: distinguish generic and rational branch primes via the actual affine coordinate Z-2, establish source dimension one and Noetherianity, apply the pinned Stacks finiteness theorem. New declarations remain candidates until strict replay. Flatness, exact rank, relative norm and actual primitive factor remain open. No manuscript certificate added; 17/43 unchanged.


## Sequential Stage 4 continuation

Run 6 (48238243830) was still compiling at deployment; its eight audits have not yet passed. The next workflow first audits the three field-product dominance and subgroup declarations, then builds and audits ten actual old-denominator declarations (including Run 6 targets and two new flatness/finite local freeness candidates). The independent subgroup track is sequenced before the old-map job to avoid concurrent heavy compilation. Target separability is explicit and must match the manuscript. No exact rank claim: the function-field degree 2*k+1 remains to be proved, then relative norm preservation/naturality and actual CRT projector specialization, abelian variety structure, RM and correspondence. Certification unchanged 17/43; no new custom axioms or manuscript edits.


## 2026-12-09: Stage 4 strict product dominance and timeout recovery

- Run 7 image job 148235614523 (48239130706, e9573b38b80769c0df81039fbd83ee7b39e0c06a): all 8 earlier subgroup declarations and 3 new declarations field_product_dominant, image_product_dominant_over_field, image_closed_subgroup_over_field passed strict axiom audits (only Classical.choice, Quot.sound, propext). Evidence artifact 16272484001. The product schematic dominance hypothesis is discharged over a field for the quasi-compact image projection, but actual CRT projector specialization and abelian variety construction remain open.
- Run 6 (48238243830), job 148078588918, timed out after 300 minutes (exit 124), last visible progress 26082/26096, peak RSS 15074084 KiB. Artifact 16273716408 is logs only, not a compiled external checkpoint. No Lean proof error established by that timeout.
- Preserve active Run 7. Next queued workflow uses 360-minute hosted job limit, restores the validated shared Run 3 dependency chain, separates import compilation from proof replay, saves cumulative checksummed Stage 4 external deltas even if interrupted, and removes the fixed shell timeout from the final proof build. A dynamic dependency budget reserves 35 minutes for recovery and audit; this is necessary because the hosted runner has a hard six-hour limit. Only strict replay certifies a proof. No manuscript changes or additional certificates; 17/43 unchanged.


## Stage 4 exact-degree and abelian image development

Preserve the running checkpoint-enabled Run 8 (48309113614). The next sequential workflow adds five degree-infrastructure candidates in integration/OldDenominatorDegreeBasis.lean (monic substitution basis and rank, actual quadratic affine rank, actual polynomial base square, double-cover field tower calculation), and one geometric image candidate in integration/PrimitiveImageAbelian.lean (proper connected geometrically reduced image of an endomorphism of an abelian variety in characteristic zero). The latter uses the already strictly audited same scheme image and product dominance. The former still requires proof of the exact Dickson polynomial degree and the actual fraction-field/function-field tower identification. Neither assumes the actual CRT image is an abelian variety. No claim of the specific primitive projector, exact generic degree, relative norm, RM, or manuscript certificates until their mathematical bridges and audits pass. Build targets included in the resumable sequential dependency campaign; proof audits conditional on successful dependency build, separate from actual old-map audit. Certification remains 17/43; no manuscript edits.


## Stage 4 Run 8/9 evidence and source repair (2026-12-09)

Run 8 (48309113614), correspondence job 148438813907: recovered pinned dependency chain, completed all 40554 dependency build jobs, published old-map-external-delta artifact 16308308440 (48654473 bytes), then failed actual proof elaboration. Exact log errors: doc comments before set_option, coefficient embedding of numeral 2, quoted local notation field access, omitted separability binder in dimension lemma, typeclass/whnf heartbeat limits. Run 9 (48348440210) failed due to local module PrimitiveImageSubgroup passed to Lake as an external build target; published same cumulative checkpoint as artifact 16314030527. Existing intervening repair a61015de excludes both local integration modules. This repair preserves that change and restricts import scanning to pinned library namespaces, records dependency targets, fixes source syntax and coefficient equality, uses explicit point-map reduction, generalizes dimension proof to any actual separable Dickson model to avoid k=0 dependent cast, explicitly includes source separability in wrapper, raises elaboration budgets, adds strict audit for the dimension helper. Eleven old-map declarations now targeted. All revised proofs still require verification. No manuscript edits or new certificates; 17/43 unchanged.


## Run 10 exact-degree / abelian image repair

Run 10 (48362984650), job 148516189449: dependency checkpoint published; actual morphism errors are addressed by the running Run 11 commit 3f310437. Four of five degree declarations (monic_substitution_basis, monic_substitution_finrank, actual_dickson_affine_rank_two, double_cover_tower_degree) printed only the three approved axioms. The overall audit failed because actual_old_affine_base_square used recursive ext on coefficients instead of RingHom.ext; its sorryAx output is rejected. The abelian image theorem failed at nonexistent IsIntegral.toIsReduced projection. Replace with explicit IsIntegral instance followed by inferred IsReduced. Add two candidates proving monicity and degree of the actual D polynomial by the verified recurrence and exact polynomial substitution rank 2*k+1. Seven degree declarations targeted; full strict independent audit still required. Preserve Run 11; sequential queue and six-hour recovery policy unchanged. The actual curve function-field and rank identification, relative norms, cleared CRT endomorphism, algebraic RM and #15–17 fidelity remain outstanding. No manuscript edits, 17/43 certification unchanged.


## Run 11 nonconstancy repair (2026-12-09)

Run 11 (48381630387), job 148583033115: selected dependency build and checkpoint publication passed. Seven of eleven old-map declarations printed only approved axioms: actual_old_denominator_over_base, actualOldDenominatorOver, actual_old_denominator_isProper, old_dickson_at_neg_two, old_affine_coordinate_difference_ne_zero, actual_dickson_curve_dimension_for_old_map, actual_old_denominator_source_dimension. Full module audit not yet passed. Single direct remaining source error at line 116: typeclass synthesis for map_sub in branch point coordinate evaluation, unexpected Module complex scalar-action search and AddMonoidHomClass goal. Downstream nonconstancy, finite, flat, finite locally free reports contain sorryAx and are rejected. Isolate elementary branch point ring-hom calculation in private helper under normal transparency, use explicit typed ring hom and map_add/map_sub, replace failing tactic in geometric proof by exact helper. Transitive strict audit of nonconstancy must include helper. Preserve Run 12 (48382253061) at a2311d16, which is compiling and also contains pending exact degree and abelian image repairs. No mathematical manuscript error established, no new manuscript certificate, no manuscript change. 17/43 remains recorded.
