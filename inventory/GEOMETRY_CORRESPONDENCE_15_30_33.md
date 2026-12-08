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
