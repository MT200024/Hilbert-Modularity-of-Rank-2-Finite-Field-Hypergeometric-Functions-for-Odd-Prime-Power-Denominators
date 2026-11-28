# Module 13 — Raynaud descent

Authoritative source: the November 24, 2026 Paper II LaTeX manuscript (`Pasted text.txt`). The relevant passage is the Raynaud exact sequence and the proofs of `lem:Raynaud-descent`, `lem:Y-rankone`, and `lem:Y-HT0` (source lines 2638–2755).

## Statement-level alignment

| Manuscript label | Lean contribution | Status |
|---|---|---|
| `lem:Raynaud-descent` | `characterSubspace`, `scalar_fixed_zero`, `kernel_eq_characterSubspace`, `commuting_preserves_characterSubspace`, `character_conjugation`, `normal_characterSubspace_stable`, `characterSubspace_mono_subgroup`, `same_quotient_same_action`, `factor_through_surjection`, `finite_image_of_finite_quotient` | Partial: abstract linear and group arguments; actual representation and descent inputs not established. |
| `lem:Y-rankone` | Stability under commuting endomorphisms supports the field-action argument; Module 12 proves numerical rank cancellation. | Partial: action by the coefficient field on the actual quotient and dimension formula still needed. |
| `lem:Y-HT0` | `finite_image_of_finite_quotient` proves the finite-image implication. | Partial: geometric quotient, triviality on the actual local subgroup, de Rham comparison and labelled weights still needed. |

## Explicit hypotheses and limitations

The manuscript identifies the toric space by twisting by the inverse cyclotomic character and taking invariants. The Lean version uses the equivalent untwisted simultaneous character eigenspace. It proves the kernel identification when the kernel transforms by that character, the quotient is trivial on the subgroup, and the character is nontrivial on that subgroup. It proves that a normal subgroup's character subspace is stable under the ambient action, and that commuting linear endomorphisms preserve it. It also constructs an actual group homomorphism through an abstract surjective quotient, and proves finite image when the quotient group is finite.

The group law on the linear operators, normality, exact sequence conditions, and the cyclotomic and trivial action conditions are explicit theorem hypotheses. The arithmetic proof of nontriviality over a finite local extension, actual Galois representation and Raynaud uniformization, descent of the quotient action, independence of the splitting field (including the equal-dimension argument), and Hodge--Tate comparison are not proved by this file. The finite quotient result must still be instantiated with the actual Galois representation. No manuscript statement is certified fully formalized by this module alone.

## Verification status

9 theorem declarations and one submodule definition, with 10 corresponding `#print axioms` commands. Static checks only: matching declarations/audits, no admitted-proof tokens, and archive integrity. The Lean executable is unavailable in the authoring environment, so compilation, linter and axiom results are pending the user's local run. The file does not overwrite earlier modules and does not depend on their local edits.
