# Proposition 15 — Dickson quotient

Status: candidate proofs pending independent Lean replay. This file is not a certificate.

The manuscript label is prop:Dickson-quotient. The three conclusions are the
hyperelliptic model of the Euler quotient, genus (N−1)/2 for nonsingular
specializations, and the inclusion of the real-cyclotomic new factor up to
isogeny. The following comparison concerns the second conclusion.

* The polynomial in Module42.manuscriptBranch is (Z−2)(D_N(Z)+2−4ξ).
  dickson_odd_branch_degree uses Module28.shifted_D for positive odd N.
* dickson_genus_eq_alternating_cech_cokernel uses the structure sheaf of the
  glued scheme and the actual affine and infinity charts.
* TwoChart.boundary_iff evaluates alternating one-cochains on the unique
  increasing edge. The differential is right restriction minus left
  restriction. Negating the left input identifies its range with the sum
  of the two restriction images.
* dickson_boundary_image uses the actual open intersection and the existing
  restriction lemmas. dicksonAlternatingLaurentEquiv transports the quotient
  through the Laurent gap coordinates. dickson_odd_genus_and_dimension
  specializes both genus and Jacobian dimension under branch separability.
* Both workflow jobs compile the new sources separately against the same
  checked dependency prefix and audit the explicit theorem lists. These
  are independent source replays with shared prerequisites.

Before certification, check all replay logs, the identification of the normalized
Euler quotient with this model, and the comparison of the constructed projector
image with the new factor in def:B. In particular the single old-denominator
complement theorem alone does not identify the primitive characters for arbitrary
odd N. No manuscript register entry is promoted here.
