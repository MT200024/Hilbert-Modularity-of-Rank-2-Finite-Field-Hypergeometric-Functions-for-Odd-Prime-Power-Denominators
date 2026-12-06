# Actual remaining dependencies, not certificates
Verified base 96d6a9123ce3210f2d95150050dedbd426092bb4, integrated run 47618342133: 536 audit rows, 0 rejected.
Authoritative labels: prop:normalization, lem:GPRV-frob-convention, prop:direct-residual, lem:Y-HT0.

- #5: proposed construction of the actual order-n character for the named prime and coefficient embedding. GPRV effective-motive trace theorem still needs a geometric bridge; the existing finite-sum reindexing is not that theorem.
- #8: proposed finite-type affine fixed locus is finite, formally etale and reduced. For the smooth proper Euler curve, the chart-to-global comparison, actual first etale cohomology, and specialization equivariance remain open.
- #24: proposed actual stable valuation-ring lattice for nonarchimedean local fields in coordinates. Actual geometric W^B, trace/determinant and Frobenius density remain open.
- #38: proposed invariant K-module coordinate isomorphism. Mathlib.RingTheory.Perfectoid.BDeRham defines the period ring, but the Galois action, B_dR invariants, filtered comparison and actual Raynaud quotient identification remain open. The source in lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207, grh/src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean, is a candidate for a separate compatibility and strict axiom review, not a verified import.

## External etale source discovery
AxiomMath/Weil 27cdb2049be62ee2911429b47f54774078450e32 (Lean v4.34.0-rc2; mathlib 16edf57de7933555826307a3d81b4391a3657a09; Stacks 012108f61d7f92a6ffc35ec3f263b6da5d438125). Actual source names:
- AlgebraicGeometry.SmallEtale.isIso_higherBaseChangeMap_of_smooth
- Weil.isIso_rationalFrobenius
- Stacks.EtaleCohomology.LAdicSheaf.traceFormula
- Stacks.EtaleCohomology.LAdicSheaf.finsum_trace_pow_eq_sum_range_three
These are not compatible oleans with current Paper II Lean v4.34.0. Independent pinned audit with explicit disk guard deployed; no full external build or Group C restart requested. Passing the external audit does not establish the GPRV comparison or port the project.
No manuscript certificate added. Preserve 17/43 until exact manuscript fidelity and strict replay pass.
