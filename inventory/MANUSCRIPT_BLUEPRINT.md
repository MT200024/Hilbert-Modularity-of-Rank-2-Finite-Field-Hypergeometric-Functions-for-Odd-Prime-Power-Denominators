# Paper II — manuscript-driven Lean blueprint

Source: authoritative November 24 LaTeX, 4,634 lines. This inventory was extracted from the actual source and reconciled against the existing certification register at `7b7d0b510a2933b9a9555f2857e5887054090383`. No original manuscript text is republished here. The machine-readable companion records exact statement ranges, immediately following proof ranges (where found), direct explicit references and citation keys. Implicit dependencies and unnumbered arguments still require human mathematical review. The graph is a reference graph, not a certified dependency DAG.

## Certification policy

- Relative target: 43/43 faithful internal statements with explicit, typed, precisely sourced literature hypotheses; no assumed original conclusions.
- Unconditional target: discharge every remaining literature premise and object correspondence. Only propext, Classical.choice and Quot.sound are allowed in the transitive audit. No sorry, admit, sorryAx or custom axioms in certified declarations.
- Current frozen register: 13 unconditional + 4 relative = 17/43; 26 open. This blueprint does not promote any statement. Re-audit frozen evidence at final integration.
- For each node maintain exact source, Lean declaration and path, frozen verification SHA/run, proof/application correspondence, explicit and transitive external obligations, and independent replay/axiom audit. Use the existing [certification register](MANUSCRIPT_CERTIFICATION_43.md) for certificate evidence and [fidelity register](MANUSCRIPT_FIDELITY_REGISTER.md) for historical details.

## All 43 internal targets

| ID | LaTeX label | Source lines | Recorded status | Explicit numbered references | Remaining obligation / existing evidence |
|---:|---|---|---|---|---|
| 1 | `thm:intro-finitefield` | 215–261 | open | — | Assemble the complete finite-field modularity theorem with exact normalization and all quantifiers. |
| 2 | `thm:intro-residual` | 275–293 | open | 45 | Assemble the complete residual theorem with precise local and global hypotheses. |
| 3 | `lem:cyclotomic-local-facts` | 375–387 | unconditional_frozen | — | Close all normalized valuation, residue and ramification clauses on the manuscript fields. |
| 4 | `lem:GPRV-applicability` | 534–542 | unconditional_frozen | — | Match GPRV curve, datum, generic irreducibility and Galois stabilizer; verify cited hypotheses. |
| 5 | `prop:normalization` | 607–624 | open | 7, 3 | Identify finite-field sums and normalizations, including generator changes. |
| 6 | `def:DO` | 678–706 | open | 16, 17 | Define DO using the actual coefficient embedding and labelled Hodge–Tate weights. |
| 8 | `lem:GPRV-frob-convention` | 807–812 | open | — | Identify arithmetic/geometric Frobenius actions and the cited trace convention. |
| 9 | `def:input-clusters` | 844–856 | unconditional_frozen | — | Identify actual root sets, clusters, additive depths and maximal proper subclusters. |
| 14 | `prop:euler` | 1084–1103 | open | — | Identify normalized Euler curve, deck action, ramification and cohomology rank. |
| 15 | `prop:Dickson-quotient` | 1148–1155 | open | 16 | Identify quotient curve, genus and Jacobian factor from actual geometry. |
| 16 | `def:B` | 1312–1323 | open | — | Construct the specified primitive Jacobian factor up to isogeny. |
| 17 | `prop:RM-algebraic` | 1337–1347 | open | 16 | Establish real multiplication on that factor, with the stated field action and descent. |
| 18 | `lem:labelled-graph` | 1439–1461 | open | 17, 22 | Instantiate the equivariant graph comparison on the actual cohomology and projectors. |
| 19 | `lem:B-irreducible` | 1509–1511 | open | 55 | Prove absolute irreducibility of the labelled factor using cited rank-one results and checked hypotheses. |
| 20 | `lem:Euler-trace-direct` | 1554–1563 | open | 18 | Establish the fixed-point sums, character orthogonality and Gauss/Jacobi identities for the actual curves. |
| 21 | `lem:odd-N-correction` | 1686–1691 | relative_frozen | — | Certified at Run 257 relative to explicit GPRV Jacobi and cyclotomic character inputs; see correspondence below. |
| 22 | `prop:B-GPRV` | 1708–1733 | open | 21, 18, 20, 7, 8, 52, 19, 51, 23, 5, 17 | Establish the precise GPRV comparison, compatible-system identification and twist. |
| 23 | `lem:B-det` | 1847–1855 | open | — | Identify the pairing, its multiplier, determinant and oddness on the actual representation. |
| 24 | `prop:direct-residual` | 1913–1926 | open | 20, 23, 51, 39, 45 | Identify the residual representation, traces, determinant, density and both character factors. |
| 25 | `lem:ratio-field` | 2019–2026 | unconditional_frozen | 24, 3 | Identify the ratio character on the actual global and local Galois groups. |
| 26 | `lem:center-bounds` | 2077–2097 | unconditional_frozen | 3 | Transport both centre identities and inequalities to the normalized closure valuation. |
| 27 | `lem:quadratic-coeff` | 2123–2136 | unconditional_frozen | — | Transport the complementary Dickson factor valuation; check signs and normalization. |
| 28 | `prop:twin-splitting-zero` | 2170–2181 | unconditional_frozen | 27, 26, 49 | Certified at frozen Run 310 by terminal_roots_fixed_generator and the reviewed specialization below. |
| 29 | `lem:pair-cluster-parity` | 2254–2259 | unconditional_frozen | 9 | Recheck the existing partition certificate at the final revision. Historical certificate: Run 151; recertified at frozen Run 200; final-head recertification pending. |
| 30 | `thm:deep-toric` | 2279–2287 | open | 28, 26, 29, 27, 10, 34 | Apply the cited DDMM criterion to the actual deep-cusp curve and prove the asserted toricity. |
| 31 | `lem:ternary-centers` | 2378–2399 | unconditional_frozen | 26, 27 | Verify the assembled ternary statement and the same valuation transport. |
| 32 | `prop:ternary-twins` | 2447–2470 | unconditional_frozen | 31, 49, 28 | Certified at frozen Run 310 by terminal_roots_fixed_generator, fixed_generator_full_branch and the reviewed specializations below. |
| 33 | `thm:ternary-toric` | 2557–2563 | open | 10, 32, 29, 34 | Apply the cited DDMM criterion in the ternary case with genus and root hypotheses checked. |
| 34 | `lem:toric-factor` | 2589–2595 | relative_frozen | 53 | **Relative certificate at frozen Run 483**: `PaperIIClean.Manuscript.ToricFactor.Focus34.lemma34_certification_candidate`, commit `043845cad6560f4d4302d9fe5155f15740daa299`; nine explicit literature inputs and semistable geometric data, reviewed in [FOCUS_LEMMA_34.md](FOCUS_LEMMA_34.md). Not unconditional. |
| 35 | `cor:B-toric` | 2621–2623 | open | 11, 34 | Derive the exact toric conclusion for B from the preceding results. |
| 36 | `lem:Raynaud-descent` | 2667–2673 | open | 3, 17 | Instantiate cited Raynaud uniformization, Tate filtration and Galois descent. |
| 37 | `lem:Y-rankone` | 2703–2708 | open | 36 | Establish actual period dimensions, field action and rank one on the labelled quotient. |
| 38 | `lem:Y-HT0` | 2738–2742 | open | 36 | Identify finite action and zero Hodge–Tate weights with the cited comparison. |
| 39 | `prop:DO` | 2758–2764 | open | 36, 37, 38, 35 | Construct the ordinary quotient and verify all DO conditions. |
| 40 | `cor:deep-DO` | 2789–2793 | open | 30, 33, 39 | Derive DO at both cusps from the actual toricity and ordinarity theorems. |
| 42 | `lem:local-weightzero` | 2848–2850 | relative_frozen | 54 | Certified at Run 257 relative to the cited local algebraicity and reciprocity inputs; see correspondence below. |
| 43 | `lem:pro-p-removal` | 2865–2878 | unconditional_frozen | — | Complete principal-unit/pro-p character removal for the actual coefficient ring and groups. |
| 44 | `lem:lattice-ordinary-ordering` | 2894–2908 | unconditional_frozen | — | Establish integral lattice, rank-one quotient and the specified residual ordering. |
| 45 | `prop:SWcheck` | 2936–2938 | open | 41, 19, 24, 25, 44, 6, 42, 43, 23 | Verify every hypothesis of the precisely cited Skinner–Wiles theorem on the actual representation. |
| 46 | `cor:V-auto` | 3009–3011 | open | 45, 41, 23 | Apply Skinner–Wiles and prove the stated automorphy and weight conclusion. |
| 47 | `lem:promotion` | 3065–3075 | relative_frozen | 51 | Certified in the rank-two Hilbert-compatible-system setting of this manuscript at frozen Run 252, relative to the explicit cited Chebotarev and Brauer–Nesbitt inputs. See correspondence below. |
| 48 | `prop:full-auto` | 3092–3100 | open | 47 | Construct the automorphic twist and full compatible-system comparison. |
| 56 | `prop:terminal-strict-audit` | 3608–3614 | unconditional_frozen | 26 | Certified at Run 270; exact normalized twin-depth inequalities for both prime ranges and both cusps. |

## Thirteen cited inputs (outside the 43)

| ID | Source label | Lines | Direct citation keys | Status |
|---:|---|---|---|---|
| 7 | `thm:input-gprv` | 727–800 | GPRV | Tracked, exact closure review required |
| 10 | `thm:input-ddmm` | 860–871 | See source context | Tracked, exact closure review required |
| 11 | `thm:input-raynaud` | 901–911 | See source context | Tracked, exact closure review required |
| 12 | `thm:input-hilbert-galois` | 929–974 | TripathiPrime | Tracked, exact closure review required |
| 13 | `thm:input-cft` | 993–1002 | See source context | Tracked, exact closure review required |
| 41 | `thm:SWquoted` | 2812–2840 | See source context | Tracked, exact closure review required |
| 49 | `thm:input-hensel` | 3436–3440 | SerreLocalFields | Tracked, exact closure review required |
| 50 | `thm:input-newton` | 3442–3446 | CasselsLocalFields | Tracked, exact closure review required |
| 51 | `thm:input-CBN` | 3448–3457 | Chebotarev, BrauerNesbitt | Tracked, exact closure review required |
| 52 | `lem:input-index-two` | 3468–3479 | See source context | Tracked, exact closure review required |
| 53 | `thm:input-poincare-toric` | 3513–3515 | See source context | Tracked, exact closure review required |
| 54 | `thm:input-rankone-derham` | 3522–3530 | See source context | Tracked, exact closure review required |
| 55 | `thm:input-rankone-global` | 3537–3545 | Neukirch, SerreAbelian | Tracked, exact closure review required |

## Parallel research tracks

| Track | Work and acceptance gate |
|---|---|
| A | #14–17: actual normalized curve, quotient, primitive Jacobian, RM; use verified Paper I geometry and pinned Stacks/Mordell, not a surrogate vector space. |
| B | #5,8,18,20,22,23: actual labelled proper cohomology and GPRV normalization/trace/polarization. Compare arithmetic and geometric Frobenius. |
| C | #30,33,35–40: actual DDMM cluster reduction, Raynaud filtration, period rank and Fontaine comparison. |
| D | #19: actual de Rham line, local algebraicity, global Artin and Dirichlet argument, purity on the same factor. |
| E | #24,45–48,1,2: residual Chebotarev and semisimplification, exact Skinner–Wiles hypotheses, automorphic comparison and final trace formula. |
| F | Independent computations, boundary audit, exact statement correspondence and strict whole-project replay. |

## Numerical and editorial review queue (not manuscript certificates)

- N=9: reconstruct character multiplicities and cyclotomic trace from actual residue field and chosen generator; independently compare to existing Lean Examples.lean.
- N=25: independently compute Dickson coefficients, Newton polygons, discriminants and separation at depths four and five; distinguish arithmetic calculations from geometric toric-rank and supersingular claims.
- p=3: audit the exact threshold 2a+2 for a>=2, and do not claim the boundary 2a+1 fails in every specialization unless proved. Check both cusps.
- Check Fourier inversion and ordinary lattice ordering against exact manuscript hypotheses. Any actual discrepancy is reported, not silently corrected.
- Keep manuscript/main unchanged; do not merge without explicit approval.

## Companion files

- `MANUSCRIPT_BLUEPRINT.json`: source-indexed nodes, direct references, citations and status.
- `MANUSCRIPT_BLUEPRINT.dot`: Graphviz reference graph. Arrow points from referenced statement to referring statement. All edges need semantic dependency review.
