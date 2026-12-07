# Manuscript correspondence review — #5, #30, #33, #35
December 7, 2026. Frozen LaTeX version 1, source lines 550–675, 727–844, 2279–2359, 2557–2583, 2589–2627. Prior normalization verification at 2b71a6b20c0dc54e4cec2665ea4d849a05810af4, Run 47781398013 job 146500963987: 159 project declarations, zero rejected, exact normalization_and_trace_assembly PASS. This is a component proof, not a final certificate.

## #5 clause audit
- Actual named prime: P maximal in ring of integers of cyclotomic F, lies over rational prime q (Lean q denotes characteristic; manuscript q denotes cardinality). Constructed residue field is actual quotient; cardinality used in sum, not characteristic. Matched.
- Prescribed order-N character from reduction and fixed coefficient embedding: matched by prescribed_residue_character, coefficient_residue_equiv and named_prime_effective_trace.
- McCarthy and GPRV specialized sum: matched to manuscript formula (lines 568–586) and external arXiv:2603.17978v1 eq.34, Def.6.3, Thm.8.15. Both lower factors normalized by trivial Gauss square, inverse generator swaps the symmetric top characters. The verified existential generator assembly is strengthened by the new universal aligned-generator lemma, pending replay.
- Good specialization: source G2 requires xi and xi-1 units, prime away from N and coefficient characteristic. New good_fraction_reduction checks nonzero/one exclusion after reduction of a good fraction, pending replay. Actual fraction from the manuscript xi, the local ring and prime-to-lambda conditions remain to be instantiated.
- GPRV geometric motive: Thm.8.15 states trace on the effective motive, not an arbitrary representation. Actual proper H1 eigenspace, Jacobi twist, good-prime geometric Frobenius and the coefficient embedding/comparison with the chosen realization remain open (#8, #14, #20, #22). Arbitrary rho/fr cannot be accepted as a complete source correspondence. No certificate promoted.

## #30 and #33
The original LaTeX requires both cusp alternatives, prime power N, p>=5 (a>=1 from global context) or p=3 and a>=2. The common proof uses ddmm_actual_padic_curve_genus_prerequisites to supply all root-cluster and genus data. New separate theorem candidates remove the extra N>=5 premise by proving it. They retain the same actual polynomial, Neron finite-extension stage and #34 deduction. Still require actual pointed Jacobian comparison and actual primitive-factor base change, valuation/local field comparison. DDMM D2 applies to the hyperelliptic curve and not an arbitrary group scheme. Existing hfactor is an unresolved original #15/#16 geometric obligation, not a literature input. Run 47785012267 was in progress during this review; do not infer its success from submission of repair.

## #35
The source assumes potential Mumford reduction of the normalized Euler curve over K_{N,v}. The existing mumford_factor_stage_deduction starts only after the actual Euler Jacobian has a toric stage; it must still be connected to Raynaud's Mumford theorem and the actual factor of that Euler Jacobian, not the Dickson model. No registration.

## Decision
Remain at 17/43. New developments are queued for independent replay and strict audit. To reach 21/43, close the actual-object comparisons and original geometric prerequisites; do not mark a conditional statement as a full relative certificate unless every additional premise is an exact cited input or a proved original predecessor. No manuscript or main changes.
