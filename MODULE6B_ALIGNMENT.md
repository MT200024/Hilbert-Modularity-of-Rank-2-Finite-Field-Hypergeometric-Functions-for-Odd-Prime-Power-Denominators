# Module 6B — Labelled graph and transfer identities

Source: the authoritative LaTeX manuscript uploaded 2026-11-24,
`Pasted text.txt`, “Hilbert Modularity of Finite-Field Hypergeometric Functions for Odd Prime-Power Denominators”.
Manuscript label `lem:labelled-graph`, equation `eq:labelled-graph-chain`, and proof (source lines 1439–1501).

| Manuscript component | Lean declarations | Scope |
|---|---|---|
| Involution (v,w) ↦ (J⁻¹w,Jv) | graphSwap, graphSwap_twice, graph_fixed_iff | Abstract vector spaces and a linear equivalence J |
| Fixed graph and projection | labelledGraph, mem_labelledGraph_iff_fixed, graphEmbeddingEquiv, graphProjectionEquiv, graph_projection_apply, graph_projection_inverse | Actual submodule and linear equivalence |
| Equivariance of graph projection | graph_preserved, graph_embedding_equivariant, graph_projection_equivariant | Given operators A,B and B ∘ J = J ∘ A |
| q_*q^* = 2, q^*q_* = 1+i | transfer_pull_injective, transfer_pull_fixed, transfer_inverse_on_fixed, transfer_range_iff_fixed, transferFixed, transferEquiv | Consequences of the stated transfer identities on abstract vector spaces over a characteristic-zero field |
| Equivariance of pullback | transfer_equivariant | Given pullback intertwines the two operators |

Not yet formalized: construction of the Euler curve and quotient on smooth projective models; divisor and cohomological transfer identities themselves; primitive idempotent and RM eigenvalue selecting exactly H^1_m ⊕ H^1_{-m}; construction of the actual J on etale cohomology; Galois action and equivariance of the geometric maps; identification with the actual labelled Jacobian factor. No full manuscript lemma is claimed verified by this file alone.

All transfer and equivariance premises appear as local theorem hypotheses; no custom axioms or sorry are introduced. These are not substitutes for proving the geometric premises. Local compilation and axiom audit pending.
