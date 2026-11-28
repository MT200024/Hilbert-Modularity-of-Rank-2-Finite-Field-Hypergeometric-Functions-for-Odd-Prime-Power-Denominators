# Module 7: Euler character sum reduction

Source: authoritative LaTeX manuscript uploaded 2026-11-24 (`Pasted text.txt`).

| Manuscript label | Lean declarations | Coverage |
|---|---|---|
| lem:cyclotomic-local-facts | prime_power_root_eq_one | Characteristic-p root-of-unity calculation; no number-field ramification or residue map construction |
| lem:Euler-trace-direct, eq:integral-Euler-trace | eulerR, eulerR_zero_iff, affineDomain, eulerSupport | Defines the scalar rational function and summation domain, not the Frobenius comparison |
| prop:direct-residual | mem_eulerSupport, eulerSupport_subset, eulerSupport_card_add_three, eulerSupport_card | Counts precisely q-3 surviving affine terms |
| prop:direct-residual | reduced_character_one, reducedEulerSum_count, card_cast_one, reducedEulerSum_eq_two | Computes the reduced sum as 2 under explicit reduced-character and divisibility hypotheses |

The residue field k has characteristic p, and F is a finite field. The function A is the reduced, zero-extended character, supplied as a function with the two properties used in the proof (zero at 0 and p-power root of unity at nonzero arguments). No character multiplicativity is needed for this calculation. The condition p divides q-1 is explicit: the manuscript deduces it from N divides q-1 and p divides N. Construction of the actual residue map and character, that divisibility from cyclotomic reduction, Frobenius trace comparison, determinants, Chebotarev and Brauer–Nesbitt, and residual semisimplification are still pending. No whole manuscript proposition is claimed complete here. Local compilation pending; no global custom axioms or proof placeholders in this source.
