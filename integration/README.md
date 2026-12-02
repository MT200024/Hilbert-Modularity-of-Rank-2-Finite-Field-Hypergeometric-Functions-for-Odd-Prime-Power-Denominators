# External algebraic geometry integration — Paper II
Frozen starting point: verified Run 442, 59deea8a0704dc0def68043d65048de8da992cd4. This experimental branch must not be merged automatically. The production branch stays on Lean 4.34.0; existing 16/43 certificates stay frozen. No mathematical statement or LaTeX changes are intended.

## Reproducible dependency pins
- Lean 4.36.0; Mathlib 6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9
- AxiomMath/Mordell 5678849972bbad0fb58362c61b553f413a33c86a; AxiomMath/Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. These are their mutually compatible published pins (Apache-2.0).
- AxiomMath/Weil 27cdb2049be62ee2911429b47f54774078450e32 uses Lean 4.34.0-rc2, Mathlib 16edf57de7933555826307a3d81b4391a3657a09, Stacks 012108f61d7f92a6ffc35ec3f263b6da5d438125. Reference only pending an isolated port and audit.

## Proof map
- #15/#16: Mordell/Jacobian/{Basic,Existence,Dimension,PicZeroFunctor,PicZeroRigidified,BaseChange,AbelJacobi}.lean; Faltings.Jacobian.nonempty_and_existsUnique_iso, topologicalKrullDim_eq_genus, exists_baseChange. Instantiate IsSmoothProjectiveCurve (projectivity, geometric integrality, smooth relative dimension one) and CurveWithDegreeOneDivisor for the actual glued curve; prove genus comparison and normalized Euler quotient identification. Existing integral/smooth/proper alone is insufficient. Use rational branch point to construct degree-one divisor, not an abstract existence assumption.
- #30/#33: search StacksFrontier for semistable models, nodal special fibres and dual graphs; apply the exact cited DDMM criterion, including base change, on the actual curve/Jacobian. No exact DDMM proof identified yet.
- #34/#35: actual degree-zero Picard pullback and norm, degree multiplication, connected kernel and isogeny; identify Neron special-fibre torus and apply the exact cited toric rank/Raynaud inputs. Mordell/AlgebraicGeometry/PicardPullback.lean contains schemePullbackClassHom_comp_left; Mordell/AlgebraicGeometry/Norm/Divisor.lean is a candidate for divisor norm (not yet a relative Picard norm theorem).
- #14/#18/#19/#20/#22/#23/#24: inspect Weil and Stacks for etale cohomology, trace and purity; do not import a mismatched dependency.
- #36–#40: search for Raynaud uniformization and semistable abelian varieties, then construct precise local and Hodge–Tate comparison. No claim that these are already formalized.

## Gate
Compile selected upstream modules; strict transitive #print axioms allowlist for each exact declaration and the wrapper. Replay actual geometry on 4.36 before specializing. Audit the complete Paper II project and dependency closure before any certification. Verify theorem hypotheses and conclusions against the authoritative manuscript. No sorry/admit/custom axioms, no automatic merge, no extra compute purchase. Imported general lemmas do not by themselves certify a manuscript statement.

## Additional search sources
https://stacks.axiommath.ai/ ; https://stacks.math.columbia.edu/ ; https://github.com/stacks/stacks-project ; https://github.com/frenzymath/Algebraic-Geometry ; https://github.com/JarodAlper/stacks-and-moduli ; https://github.com/AxiomMath/axiom-lean-engine ; https://github.com/CBirkbeck/EGAI ; https://github.com/math-inc/RiemannHypothesisCurves . These are discovery candidates; repository existence, version, license, declaration, and transitive axiom audit are required before importing.
