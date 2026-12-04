# Focused lemma #34 — lem:toric-factor

Source: original Nov 24 LaTeX lines 2589–2617. Goal: for a nonarchimedean local field L and abelian subquotient B of J up to isogeny, if J has totally toric semistable reduction, B becomes totally toric after a finite extension; its torus splits after a further finite extension.

## Literature boundaries

- Mumford, Abelian Varieties, §19 (Poincare complete reducibility): choose complement and isogeny, using actual subquotient hypothesis.
- SGA 7 I, Exposé IX, Théorème 3.6: common finite extension with semistable reduction.
- Bosch–Lütkebohmert, §1, cited input-poincare-toric: toric rank invariant under isogeny, additive under products; preservation of toric rank of already semistable J under extension.
- Neron model semiabelian identity component: dimension of torus plus abelian quotient equals dimension of generic fibre; zero-dimensional abelian quotient is trivial, giving inclusion isomorphism.
- Finite splitting of a torus over residue field and lifting to a finite unramified local extension. The earlier character_lattice_finite_galois_field theorem is available for the first step.

## Submitted candidate

Focused34ToricFactor.lean has actual commutative group schemes over fields, finite field extensions, underlying base-changed schemes, finite surjective morphism, actual special-fibre and torus schemes, and split Laurent-coordinate scheme. full_toric_rank_on_common_stage proves the dimension deductions and isomorphism of the torus inclusion. lemma34_relative_assembly assembles the finite common stage, full toric rank, and further finite split stage, relative to explicit typed literature data.

## Still required before certification

The current interface does not yet bind the actual Neron model identity component and its residue field to the valued local extension, establish compatibility with group-scheme base change and product, or derive CommonStage existence from the actual subquotient and local-field hypothesis. Nor does it prove that the split-stage residue extension is the residue field of the local extension and that its scheme isomorphism respects the split torus group law. These are manuscript-fidelity obligations, not arithmetic rank obligations. Do not mark #34 certified from a successful compilation of the relative assembly alone. No original conclusion assumed, no custom axiom or sorry introduced. Keep count 16/43, main and LaTeX unchanged. Work on #34 only in this branch.

## Geometric correspondence batch after successful Run 476

Original relative proof retained. The new LocalExtension uses IsNonarchimedeanLocalField on both fields, the actual valuation integer subrings, a local ring map agreeing with the field embedding, and the induced residue field map. local_residue_map_commutes proves the residue square. unramifiedIntegers specifies equality of the extended maximal ideal with the target maximal ideal (ramification index one); no arbitrary residue extension is introduced. groupBaseChange is Mathlib's actual Over.pullback.mapCommGrp. NeronModelData specifies a smooth separated group model over the actual DVR with generic group-fibre isomorphism and smooth-test mapping property. NeronIdentity identifies the open subgroup with the connected component of the actual identity. GeometricReduction binds torus, abelian quotient and rank data to that group. IsAbelianSubquotient specifies actual group morphisms with closed subgroup, quotient and isogeny. GeometricCommonStage uses actual base-changed groups and the categorical product in CommGrp. splitCoordinates uses natural multiplicative equivalences of scheme-valued points with tuples of units; splitting is along the actual residue map. geometric_rank_argument and lemma34_geometric_relative assemble the proof without assuming B totally toric. Await strict replay.

Remaining before certification: verify that the semiabelian quotient is the actual quotient by the torus (kernel exactness), that the torus is geometrically a torus even before splitting, that all literature input clauses match their cited results, that existence/common finite extension and splitting are instantiated (or explicitly recorded at the exact typed theorem boundary), and that the ramification-index-one condition and finite residue extension give the cited unramified extension. The new theorem is conditional, not a proof of the Neron existence theorem. No certification count increase until review and strict pass. No changes to main or original LaTeX.


## Source-level correspondence review (Run 479 frozen baseline; exactness batch)

Run 479, commit 8027c0de8b07f999dc61036ed55573005f682142, job 144914924940: 8994 jobs, strict audit PASS, 4385 PASS rows. local_residue_map_commutes, geometric_rank_argument, lemma34_geometric_relative individually PASS with only standard axioms.

Reopened original manuscript 2589–2617. Checked literature statements directly:
- Poincare complete reducibility: Mumford, Abelian Varieties §19 (manuscript input); corroborating explicit subvariety and quotient argument at https://public.websites.umich.edu/~asnowden/teaching/2013/679/L04.html. The input applies to the closed abelian subgroup C of J, its quotient D, and the isogeny D -> B; the complement follows by two applications of reducibility and symmetry/transitivity of isogeny, not by assuming total toricity.
- SGA 7 I IX 2.1.5 and 2.1.9–10: actual semiabelian exact sequence and dimension identity. IX 2.2.6–7: toric rank is an isogeny invariant and largest subtorus is additive. https://grothendiecksga.com/read/sga7/en/9-2.html
- SGA 7 I IX 3.3 and 3.6: semistable identity-component base change and potential semistability, including a finite separable extension in the local case. https://grothendiecksga.com/read/sga7/en/9-3.html. Apply potential semistability to both factors, then take a common finite extension; stability for J follows from 3.3. Do not assert that the whole Neron model commutes with ramified base change.
- Finite etale lifting of residue extensions: Stacks Lemma 10.153.7, tag 04GK, https://stacks.math.columbia.edu/tag/04GK. A nonarchimedean local field is complete with a finite (hence perfect) residue field; the ring of integers is a henselian DVR. A finite splitting extension of the residue torus therefore has an unramified lift. In the submitted interface the map of residues is induced from the actual integer map and unramifiedIntegers gives ramification index one. The further Neron identity comparison follows from IX 3.3, not from a bare scheme identification.

New exactness declarations: SemiabelianExact binds the torus to the actual fibre over the unit and requires a finite residue splitting field. exact_kernel_iso_of_unit_iso derives the underlying isomorphism from the pullback. splitCoordinates_of_groupIso transports multiplication and naturality. FurtherNeronStage requires the actual further base-changed abelian variety and identity-component comparison. lemma34_exact_relative derives split reduction of the actual further identity component from the torus splitting and the rank argument.

Remaining certification conditions: new strict replay must pass. Common-stage existence and the further splitting/lifting theorem are still packaged explicit typed literature inputs; confirm all source-to-Lean representations (including finite residue splitting transport and the group-level zero-quotient criterion) and review the quantifiers before marking the manuscript. No certificate of unconditional formalization of SGA 7 or Mumford is claimed. Do not mark #34 complete until this review is finished. No new sorry or axioms introduced. Main and original LaTeX unchanged.


## Final focused literature-application candidate

Run 480 was still compiling when this independent final batch was prepared. The frozen successful baseline remains Run 479. Original source lines 2589–2617 reread. SGA 7 IX 2.1.5, 2.1.9–10, 2.2.6–7 and 3.3, 3.6, Stacks 04GK, and the Poincare complement argument were rechecked against the source pages linked above.

New PoincareComplement separates the complement and its product isogeny from reduction. ComplementSemistableStage identifies the base changes of the same complement, product and isogeny by commuting group-scheme diagrams and includes exactness for all three reductions. ResidueExtensionLift attaches a specified finite residue extension to an actual local extension with residue field isomorphism over the base. IdentityBaseChangeData describes the specified further extension without assuming splitting. groupBaseChangeCompIso uses actual Mathlib functor composition, torusGroupIsoOfUnitIso uses the exact kernel and the zero-dimensional abelian variety unit, and split_after_actual_residue_lift applies general residue lift and split-base-change statements to the finite splitting witness. lemma34_certification_candidate applies the nine individually named universal literature propositions, derives the rank equality, constructs the group isomorphism, and transfers split coordinates to the actual further special identity component.

### Clause-level audit of the candidate

- Hypotheses: local field typeclass, genuine abelian group schemes, original exact semistable reduction RJ, full toric rank, actual subquotient group morphisms.
- Mumford §19: poincare; applies to subvariety, quotient and isogeny. No reduction hypothesis.
- SGA 7 IX 3.6 and standard base-change of product/isogeny: commonSemistability; uses the supplied complement, common finite extension and actual base-change diagrams, not total toricity of B.
- SGA 7 IX 3.3: rankStable and identityBaseChange (semistable identity components, not whole model).
- Product/isogeny dimension: dimIsoProduct; SGA 7 IX 2.2.6–7: rankIsoProduct. Applies to exact semistable groups, derives equality by existing abelian_parts_vanish.
- Zero-dimensional abelian variety is the trivial group: zeroDimUnit; actual kernel gives group iso. The conclusion is derived independently of GeometricReduction.inclusion_iso_of_zero.
- SGA 3 torus classification: finite residue splitting is contained in SemiabelianExact. Stacks 04GK plus local-field theory: liftResidue is quantified over arbitrary finite residue extensions, not a torus-specific splitting assertion. Standard split torus base change: splitBaseChange. Actual residue map and groupBaseChangeCompIso relate the splitting witness to the lifted extension.
- Conclusion: B has semistable reduction with zero abelian quotient and identity component isomorphic as a group to its torus of rank dim B, then split identity component over a further finite unramified extension.

### Certification gate

This is a candidate relative to explicit literature assumptions, not a theorem proving those general results. The exactness interfaces, common-stage theorem (including base-change diagrams) and finite-etale lift must be accepted as precise translations of the listed sources. In particular the dimension/product and semistability input is packaged from multiple standard results, and the zero-dimensional abelian variety and split-torus base-change facts are explicit external inputs. All new Lean declarations must pass compilation and strict audit at this commit before recording any certificate. No certificate or count change in this batch. Preserve all earlier declarations, main, and original LaTeX.
