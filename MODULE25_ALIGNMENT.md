# Module 25: Indexed cyclotomic centres

Source: authoritative Paper II, Pasted text.txt, uploaded November 24, 2026.

- `lem:center-bounds` (line 2077) and `eq:center-distance`: positive half-range `0 < j` and `2*j < N`; for odd N this is equivalent to the manuscript range. Actual field-valued centres and rational normalization of `Valuation K ℤᵐ⁰`. Both offset identities; distance for j < k uses k-j instead of j-k (the normalized inverse-difference identity is also proved). Distinct centres are proved, not assumed.
- `lem:ternary-centers` (line 2378): put N=3^(b+1). Prove uniqueness of the order-three index and the non-simultaneous divisibility of k-j and j+k by 3^b, using arithmetic of the half-range. Use the verified Module24 root-order formula to bound the larger-order root difference by 1/6 and the other by 1/2. Derive the 2/3 distance bound and equality of the negative-centre offset to 1 iff j=3^b.
- `lem:quadratic-coeff`: supporting centre calculations only. The actual derivative identity and unit valuation of the other factor of c^2-4 are not established here.

## Remaining obligations
The discrete valuation is an actual Mathlib valuation with nonzero logarithm of the prime value, not an arbitrary additive function. Instantiation in the manuscript's chosen local field, identification with the normalized rational p-adic valuation, local completion degree, derivative coefficient calculation, and Hensel lifting remain. The rational helper vnorm is not an extended valuation at zero; use the offset/distance formulas for the nonzero differences as proved. No full numbered manuscript statement is certified by this new candidate alone.

## Verification
18 theorem declarations, 3 definitions, 21 corresponding `#print axioms` commands. Static inspection only: no Lean executable is installed in the generating environment. Local compilation and warning-free Lake build are required. No previous module is overwritten.
