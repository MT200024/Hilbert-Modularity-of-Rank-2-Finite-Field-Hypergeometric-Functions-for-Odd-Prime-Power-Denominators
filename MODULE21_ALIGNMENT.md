# Module 21 — Teichmüller characters

## Source

Authoritative manuscript: `Pasted text.txt` (Hilbert Modularity of Finite-Field Hypergeometric Functions for Odd Prime-Power Denominators). SHA-256: 6a084814b89e29a1bce9ff1ebf9afa766050a0d210796c86d1b6b3adcbb7d72b. The 56 statement labels and line numbers from Module 20 were checked against the source again.

## Mathematical scope

* Lines 2865–2892, `lem:pro-p-removal`: a commutative local ring R, maximal ideal m, actual quotient k=R/m, finite k of characteristic p, and m-adic completeness are the setting. `teichRing` uses Mathlib's actual Teichmüller map on the perfection of k and the lift of the identity of the perfect finite field. `teichUnits` is the induced unit homomorphism. `teich_ring_reduction`, `teich_unit_reduction`, `teich_units_injective`, `teich_unit_pow` prove the section and root equation. `unit_root_unique` uses the previously verified Module 16 reduction theorem; `teich_unit_exists_unique` proves existence and uniqueness among roots of the q−1 equation when R is a domain. The exponent q−1 is nonzero in k. Thus the lift is prime-to-p torsion, not an assumed character.
* `teichCharacter` constructs the finite-image character for a given residual homomorphism. `removedToPrincipal` is an actual homomorphism into the Module 20 principal-unit subgroup. The recovery formula and finite inertia image reuse Modules 14 and 20, with the finite lift now supplied by the construction. A global residual character can be lifted by the same map on its entire domain and then restricted; identification of the actual global character is still needed.
* Lines 2936–3007, `prop:SWcheck`: supports the character-removal component of condition (iv); does not establish that proposition in full.

## Remaining obligations

No claim that the actual ring of integers of a finite extension of Q_p has been instantiated with these typeclasses here. Need its adic completeness and finite residue field, continuity of the lift and removal, cofinality of congruence kernels among open kernels, and the closed pro-p image/quotient argument. Finite inertia of the original character remains a hypothesis, not an independently verified de Rham consequence. Local reciprocity, geometric inputs, modularity lifting and the full manuscript theorem remain open. No full numbered manuscript statement is certified by this candidate alone.

## API and verification

Consulted the public Mathlib v4.34.0 sources: `Mathlib/RingTheory/Teichmuller.lean`, `Mathlib/RingTheory/Perfection.lean`, `Mathlib/FieldTheory/Perfect.lean`, `Mathlib/RingTheory/Ideal/Quotient/Basic.lean`, `Mathlib/FieldTheory/Finite/Basic.lean`. The quotient field instance is local; no global instance is added. The file has 14 public theorems, 5 public definitions, 1 local auxiliary field instance and 19 audit commands for the public declarations. Static inspection only; Lean is unavailable in the current environment. Local compilation and clean axiom audits required. No explicit admitted proof or custom axiom is introduced. No earlier modules or manuscript files are modified.
