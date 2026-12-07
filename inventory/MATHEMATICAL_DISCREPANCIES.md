# Mathematical discrepancies and open obligations

Authoritative source: November 24, 2026 LaTeX, frozen 4634 lines. Do not change manuscript or existing theorem statements to make verification pass.

| ID | Category | Status | Evidence / required review |
|---|---|---|---|
| D001 | Numerical N=9 | Independent arithmetic matched | Generator order 288, multiplicities (40,36,31,36,20,20,36,31,36), point counts (15,315) for N=3 and (27,327) for N=9. Full trace and kernel replay in new campaign pending. |
| D002 | Numerical N=25 | Independent arithmetic matched | Dickson coefficients and all 26 translated coefficient valuations at depths four and five, Newton polygons. Independent determinant and ramified residue verification deployed, pending CI. |
| D003 | Ternary boundary | Open proof review, not a confirmed error | At depth 2a+1, the general formula s=(1+e)/2 does not imply s>1 for every e. Depth 2a+2 implies s>1. This does not prove failure of separation for every boundary specialization. Review actual clusters, both cusps and Remark 4.12. |
| D004 | Fourier inversion | Open correspondence | Check actual chosen residue character, signs, Gauss/Jacobi conventions and zero terms, especially #5/#20. |
| D005 | Ordinary ordering | Open correspondence | #44/#45: check common ordering, stable lattice, lower-right quotient character, local ratio nontriviality and determinant conventions. #44 has frozen certificate; final integration review remains. |
| D006 | Reported title typo | Not reproduced in frozen source | November 24 title has “Denominators”, not “Denominatorss”. Do not edit a different revision by inference. |
| D007 | Bibliographic TripathiPrime | Open editorial verification | Check exact current bibliography entry; do not invent year/arXiv number. |
| D008 | Geometric comparisons | Open mathematical obligations | Affine-to-proper normalization, actual Jacobian/RM and period-ring identifications are not consequences of successful component builds. |
| D009 | Infrastructure | Separate from mathematical errors | Timeout, cache eviction, runner shutdown and Lean elaboration failure are tracked in workflow evidence, not asserted to disprove the manuscript. |

No confirmed mathematical contradiction has been established by these checks. Record new discrepancies with exact statement/line, hypothesis, counterexample or proof of failure, source revision, and reproducible evidence. Do not mark a mathematical error resolved merely by altering a Lean statement.
