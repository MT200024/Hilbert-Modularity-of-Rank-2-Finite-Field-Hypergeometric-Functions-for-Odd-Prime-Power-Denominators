# Native geometric dependency integration

This experimental branch is separate from draft PR #2 and from the active Lean 4.36 Stacks–Mordell integration. It preserves the original manuscript. The targets are actual upstream definitions/theorems, not substitute geometric structures.

| Dependency | Pinned revision | Lean | Mathlib |
|---|---|---|---|
| Weil | 27cdb2049be62ee2911429b47f54774078450e32 | 4.34.0-rc2 | 16edf57de7933555826307a3d81b4391a3657a09 |
| FLT | 9b206551518fab091d7c5170fece4e0f414646cc | 4.36.0-rc1 | 625d8914199bc567cca9b91f90e8e5afafa5ae51 |
| Existing Stacks/Mordell | ea58435651f8d008abd1b5ec5e534e75a56957bb / 5678849972bbad0fb58362c61b553f413a33c86a | 4.36.0 | 6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9 |

Weil uses Stacks 012108f61d7f92a6ffc35ec3f263b6da5d438125. Do not mix compiled artifacts from these toolchains. Native stages audit individual constants and actual degree-one cohomology specializations; only standard axioms are accepted. Native success does not establish that the theorem ports to Paper II or that manuscript hypotheses hold. FLT's Automorphic.lean cyclic_base_change and KnownIn1980s/EllipticCurves/WeilPairing.lean contain sorry; excluded from certified imports. No Skinner–Wiles theorem claimed.

Next steps after native verification: port exact relevant dependency slice onto a coherent Mathlib/Stacks version, construct actual Euler curve over finite residue fields, instantiate smooth/proper/connected hypotheses, identify Galois action, deck projectors and twisted fixed-point formulas, connect with actual Jacobian and primitive factor. #8, #14, #18, #19, #20, #22, #23, #24 require these comparisons. #36–#39 still require actual Raynaud/period/local degree and Hodge inputs. Keep 16/43 until full correspondence. Native jobs use standard Linux runners, bounded swap and checkpoints; failure or timeout remains a blocker, not proof.

Deployment revision b9de85983969b97aaeee3ac3e0376f6fe5280109. Request native upstream verification on the isolated integration branch. No change to PR #2 or its manuscript certificate.
