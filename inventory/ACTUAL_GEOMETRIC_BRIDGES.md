# Actual geometry and external-input bridge requirements

Authoritative source: original LaTeX, 2026-11-24. No manuscript changes. This is a work register, not a Lean theorem or a certificate.

## Actual Galois representations (#8, #18, #22, #24, #45)
Use Field.absoluteGaloisGroup with Krull topology and continuous linear representation. Source FLT GaloisRep, map, conj, det, arithmetic Frobenius and cyclotomic character at 9b206551518fab091d7c5170fece4e0f414646cc. Seven selected declarations passed native axiom inspection. First compatibility port uses actual Mathlib Galois group and restriction map; conjugation, determinant, profinite Frobenius and cyclotomic character compatibility are further porting targets. Actual geometric Frobenius identification remains separate.

## #37 local completion degree and period rank
Module46.completion_ramification_le_finrank and Module46.real_padic_completion_degree in PaperIIClean/CompletionDegreeBound.lean already prove the lower bound and the exact real cyclotomic degree over the standard p-adic field with Module38.padicEmbedding. The exact degree has a strict PASS row in full Run 463, job 144782073588, revision 3bc6a4891d39c10592514350206c21bf162761de. LocalDegree.period_rank_one_of_lattice_rank applies this result to the scalar extension of a free integral lattice. To finish #37, construct the Raynaud period lattice of the manuscript's abelian factor, prove its integral rank, and construct the compatible action of the local coefficient field. The newly submitted application requires its own audit.

## #5 normalization (LaTeX 607–676)
Given actual residue character chi of order N, align exponent parametrization, derive top characters chi^m and its inverse, reindex genuine Gauss sums. Still prove chi is the specified residue character of exact order N, identify GPRV equation (34), lower Gauss factors, admissible inverse generator change, apply G2 at exact good primes and coefficient characteristic, use #8.

## #14/#18/#20 actual Euler cohomology
Actual affine coordinate ring F[x,U]/((1-x)U^N-x(1-xi*x)), localized away from 1-x; actual structure morphism to Spec F. Next construct smooth proper normalization containing this chart by the actual open immersion and verify geometric connectedness, ramification, deck action, cohomological rank. Port Weil rational cohomology, Frobenius, trace and pairing results only after native audit and compatible toolchain. Need transfer maps of actual quotient, not a separately supplied vector-space model. Native Weil candidate purity and pairing not yet verified.

## #11 cited Raynaud (LaTeX 901–913)
K/Q_p finite, B/K abelian variety, finite Galois L/K with split totally toric reduction of dimension d. Obtain split torus T/L, cocharacter lattice X_*(T), period lattice Y isomorphic to Z^d and G_L-equivariant exact sequence 0 -> X_*(T) tensor_Z Q_p(1) -> V_p(B)|G_L -> Y tensor_Z Q_p -> 0. Mumford curve over L implies its Jacobian is split totally toric. Need actual Tate module, torus, lattice and maps, not assumed conclusions about B. Derive finite-image period quotient using constructed descended action and actual finite quotient Gal(L/K); verify RM action and independence of splitting extension.

## #38 Hodge–Tate (LaTeX 2738–2756)
Actual finite-image representation trivial over finite Galois L. Over L compute de Rham module L tensor_Qp Y_Qp with degree-zero filtration; use Galois descent to obtain correct dimension over K and all labelled HT weights zero. Brinon–Conrad section 6.3 and Prop 2.4.6. Need actual B_dR, filtration, invariants, comparison and scalar extension. Existing supplied weights function is not a Hodge–Tate construction. Do not assert the conclusion by introducing an arbitrary predicate or new axiom.

## #41 / #45 Skinner–Wiles (LaTeX 2812–2843, 2936–3007)
Cited Theorem A: F/Q real abelian, odd p, E/Q_p finite, continuous absolutely irreducible rank-two rho, finite ramification set, reducible residual semisimplification chi1+chi2 on a stable lattice. (i) field cut out by ratio abelian over Q; (ii) ratio at every complex conjugation = -1; (iii) ratio nontrivial on every decomposition group above p; (iv) a single ordering, at every w|p upper triangular with diagonal phi_i times Teichmuller lift of chi_i, lower-right phi2 factors through pro-p quotient and finite image on inertia; (v) determinant psi*eps_p^(k-1) for finite-order psi and k>=2. Conclusion: associated to a Hilbert modular newform. Use actual base, coefficient field, Galois representations, stable lattice, decomposition/inertia groups, residual characters, and automorphic Galois comparison. Cite theorem as precisely typed explicit input only when these objects are available; check its application clause by clause. No generic unverified implication from an arbitrary list of propositions to automorphy. FLT Automorphic file contains sorry; not used as verified input.

## Certification boundary
All candidate declarations require kernel and strict axiom replay. The remaining mathematical geometry and exact external hypotheses are open. 16/43 unchanged. A successful native audit does not imply a successful cross-version import.

## Actual specialization follow-up

Pinned Mathlib LinearAlgebra/Dimension/StrongRankCondition.lean confirms that LinearMap.finrank_le_finrank_of_surjective takes the linear map implicitly; repair invocation. Use Algebra.finrank_eq_of_equiv_equiv with the existing actual rational-completion/p-adic equivalence to transport degree, then specialize the upper bound to Module44.realCyclotomicField and real_global_degree. Also restrict the FLT-inspired continuous Galois representation through the actual number-field completion map. Six new declarations await replay. The earlier lower-bound entry is superseded by the Module 46 verification recorded above. The decomposition-group identification needed for these representations and their geometric realization still require proof.
