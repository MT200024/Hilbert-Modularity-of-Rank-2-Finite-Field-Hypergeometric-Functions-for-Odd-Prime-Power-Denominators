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
