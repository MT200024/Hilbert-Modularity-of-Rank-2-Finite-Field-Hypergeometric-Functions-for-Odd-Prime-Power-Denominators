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

## Run 104 — verified genus component (2026-12-24)

Frozen revision 87559b3ce778289e7f9e7c21c792c27d1ea619b5; run 51635423414, jobs
159627346226 and 159627346327 both successful. All five named genus
declarations, including dickson_branch_separable_nonsingular and
dickson_odd_genus_and_dimension_nonsingular, passed the strict audit in
both source replays against the pinned v4.36.0 dependencies. All six
workflow jobs succeeded. This establishes the nonsingular genus and
Jacobian dimension component, without an extra separability premise.
The full Proposition 15 certificate remains open: actual cyclic
quotient transfer, exact primitive factor correspondence, final
model/field fidelity and the v4.34.0 replay are not discharged.
Run 104 artifacts 17789788273 (dependency delta) and 17790457448
(audited prefix) have recorded SHA-256 digests; full independent
archive validation has not been performed. No certificate promotion.

Next candidate: actual Euler deck automorphisms on the normalized
Kummer field and their intertwining with inversion. These are needed
to transport the cyclic subgroup action to the quotient geometry and
prove the transfer identity; they are not a replacement for that
identity. New declarations are subject to strict verification.

## Run 106 — verified deck action (2026-12-24)

Revision 9b2445308ceefb9120f14cf08d55dbbada6b0c9d; run 51670770848 completed all six jobs successfully.
The euler-field job 159722302928 strictly audited the eight deck-action declarations,
including eulerDeck and deckHom_involution_intertwines. Both geometry jobs
159747550914 and 159747550997 replayed the five genus declarations successfully.
This is v4.36.0 integration evidence only, not a Proposition 15 certificate.
Next candidate: actual affine and infinity coordinate subalgebras and their deck
algebra equivalences in the concrete Euler field. Smooth proper scheme identification,
overlap gluing, cyclic transfer, primitive factor and final v4.34.0 replay remain open.

## Run 107 — verified chart deck actions (2026-12-24)

Revision 01aecebea99a4a6590bbbe02f0d40e838ee838cb; run 51687217763 completed all six jobs successfully.
Euler-field job 159776600125 audited the 13 new chart-ring declarations;
geometry jobs 159794377672 and 159794377737 replayed the five genus declarations.
This is v4.36.0 evidence only. The next candidate proves equality of the
actual inverse-coordinate chart subrings and deck stability. Localization
universal property, chart presentations, proper gluing, cyclic transfer,
primitive factor correspondence and v4.34.0 replay remain open.
No manuscript certificate promotion.

## Parallel replay for Proposition 15

The manuscript proof at lines 1148–1236 uses the invariant coordinates
Z = U + U⁻¹ and W = V(U−1)/U^((N+1)/2). Definition 16 at line 1312
selects the new factor up to isogeny over K_N. The sentence following
the definition describes the adjacent-level map at N = p^a.

| Claim | Evidence being tested | Scope |
|---|---|---|
| Quotient model | actual_euler_fixed_field and Prop15QuotientCharts | Field generators, chart exchange and stability of the overlap. The identification of the resulting quotient scheme with the smooth projective Dickson model remains open. |
| Genus | DicksonOddGenusDimension, twice | Odd N, characteristic zero and rational parameter different from 0 and 1. |
| Cyclic transfer | Prop15CyclicTransfer | Pullback sends U to U^p, commutes with inversion and identifies the cyclic invariants on functions after adjoining a primitive root. This does not yet prove transfer on Jacobians. |
| New factor | Prop15OddPowerIsogeny and Prop15CharacterProjector | The geometric complement at adjacent levels includes the step from p to 1. The character criterion requires a geometric transfer identity on the same realization. |
| Replay | Separate 4.36 workers and the frozen 4.34 algebra worker | The legacy worker checks only the elementary projector and character calculations. The external geometry still needs full replay. |

The five matrix workers can start independently. The geometric isogeny
uses the checked Jacobian and genus builds. The final job compares the
evidence from this run and records outstanding obligations. Passing that
comparison alone cannot justify a register change. Before registration,
check a single assembled theorem over K_N, including the identification
of the new factor and the scope of the odd-denominator claim.

## Checked evidence, 25 December 2026

* Whole-paper Run 3, 51761621938, at 0b2c076a69d8a2dd9717a0d24380bd4febbe073d passed all eight tracks and the comparison job. A and H agree on EulerQuotientGeometry (58 rows) and PointedJacobianIntegration (5 rows). The ledger marks the separate geometry inputs as different.
* Geometry Run 112 at f6e22389eb6795055aa69b0c6feb6261c97f3859 passed the five character declarations on both Lean versions, jobs 160022292008 and 160022291558. The initial chart and transfer attempts failed.
* The repaired field jobs 160024753911 and 160024753587 in run 51763757869 at fd11a0b77ee292cb179053ea43c95d796032195e passed 5 chart and 14 cyclic transfer declarations. In particular, cyclic_invariants_eq_old identifies the fixed functions and oldPull_fixed_iff handles inversion. These are function-field statements.
* The injectivity proof in DicksonAffineFaithful uses transcendence of Z and integrality of the affine ring. Its target is equality of the field generated by the ring image with the invariant field. It is a candidate until the strict audit passes. Branch separability and degree must use the actual nonsingular specialization.

The register remains open. Interpret the above as revision-specific evidence only.

## Norm kernel comparison

The four declarations in DicksonPrimitiveLabels passed in job 160028481135 at
4e43a7437ef2e9be7e512baa9cb45556e95308a1. The label criterion depends on
the transfer and eigenspace hypotheses. At a prime power the intersection
of norm kernels reduces to a single kernel.

Prop15NormKernel tests a complementary scheme-theoretic statement. For
a homomorphism a from an abelian variety into the source Jacobian killed
by norm, composing with the cleared projector is multiplication by the
degree on a. Multiplication by this degree on the domain is surjective
in characteristic zero and schematically dominant. The image factorization
then descends to a itself. This would characterize the constructed image
among abelian subvarieties killed by norm, including the same image in the
complementary isogeny. Applying the character comparison still needs the
pullback-of-norm formula on the geometric realization.

## Descent from the Euler space

The individual deck transformations do not in general preserve the
inversion-invariant subspace. DicksonQuotientDescent therefore acts on
Euler vectors before pushing them down. The two quadratic trace identities,
the pullback and norm squares, equivariance, and the Euler cyclic trace
give the quotient pullback after norm on these pushed vectors. Filtering
a spanning family one prime at a time then identifies the simultaneous
kernel with the span of the coprime labels. This argument is conditional
on the stated geometric inputs. It does not construct a geometric
realization, and cannot itself certify the identification in Definition 16.

## Run 118 — verified norm-kernel component (2026-12-25)

Revision 18596081fabec3441e087d71b079c2bcf79a96f9, run 51785764698:
all 12 jobs completed successfully. Jacobian specialization job 160116531183
strictly audited all five Prop15NormKernel declarations, including
projector_universal_norm_kernel, and odd_power_complement_isogeny.
Independent projector job 160116531149 passed. Review job 160127951874
passed; the review script still records the label OPEN. The full geometric
transfer and cyclotomic projector comparison remain unproved.

Next candidate Prop15CyclicCharts restricts the verified field embedding to
the two actual chart rings and overlaps. The chart and overlap compatibility
is checked by both the transfer and independent replay jobs. This is not
finite-flatness or a Picard transfer certificate. No register promotion.

## Run 119 — cyclic chart maps verified (2026-12-25)

Revision f12e5aa0d129b35b00c093b53f556776db6e2caa, run 51800717731: all 12 jobs passed.
The eight cyclic chart declarations were audited in transfer and replay.
Independent projector job 160163501900 (122 PASS rows), Jacobian specialization
160163501922 (156 PASS rows), and review 160178466977 succeeded. Review remains OPEN.

Next candidate constructs the monic chart quotient X^p-U_n and its actual
surjection to the Euler chart via the existing pullback. Injectivity, the exact
finite-free rank, scheme gluing and geometric Picard transfer remain outstanding.
No certificate promotion.
