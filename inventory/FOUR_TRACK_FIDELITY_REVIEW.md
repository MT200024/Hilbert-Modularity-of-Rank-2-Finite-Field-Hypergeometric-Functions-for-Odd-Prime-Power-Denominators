# 21/43 milestone: fidelity and evidence review

The authoritative November 24 LaTeX statement labels are unchanged. Baseline register 17/43 (relative historical certificates). Run 5: #24 (351 audit rows, zero rejected) and #38 (68, zero rejected) passed; #5 dependent rewrite and #8 separability elaboration errors repaired in commit 9ce192b4a3231999760cda722592b14474a4d702. Previous boundary certificates remain frozen.

| ID | New candidate / fidelity | Still open |
| --- | --- | --- |
| #5 prop:normalization | Actual reduction of integral roots of unity at the prime quotient; exact order; Gauss normalization | Comparison of integral roots with the specified coefficient embedding, effective GPRV motive trace and good-prime hypotheses |
| #8 lem:GPRV-frob-convention | Actual linear-map trace under the intertwiner and point-count identity; affine simple roots | Smooth proper Euler-curve fixed-point multiplicity, actual etale cohomology and base change, GPRV geometric eigenspace |
| #24 prop:direct-residual | Common compact orbit bound in an increasing open lattice exhaustion, finite generation, full field span and stability | Instantiate valuation-ring exhaustion, identify actual geometric representation/lattice and reduction, #20 trace, #23 determinant, density and dual |
| #38 lem:Y-HT0 | Construct scalar delta identity using finite Galois primitive-element interpolation | General invariant basis (spanning and independence), actual #36 quotient, Fontaine period spaces and labelled weight comparison |

Dependencies #20, #23, #36 are not certified by importing their algebraic components. Integrated replay imports only selected lightweight modules; no external Stacks/Mordell build. A successful integrated audit will certify only its declarations, not automatically the four manuscript statements. Do not increment the register until all applicable correspondence hypotheses are established and exact statements independently replayed. No main or manuscript changes.

## Integrated workflow first attempt
Run 47611850019: TraceComparison8 (26 audit rows, 0 rejected), CompactLattice24 (353, 0 rejected) passed. PrimeReduction5 failed only on unfolding the primitive-root coercion; GaloisDescent38 failed on the field-inverse map lemma and Fin-to-range sum elaboration. Integrated job skipped. Earlier Run 6 (47611570191) passed both repaired exact-order and simple-root components (133 and 24 audit rows, zero rejected). This patch fixes the three localized errors; fresh same-commit integrated replay required. No additional manuscript certificate.
