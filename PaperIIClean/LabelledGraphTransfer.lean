import Mathlib

/-!
Paper II: authoritative LaTeX manuscript uploaded 2026-11-24.
Labels: lem:labelled-graph, eq:labelled-graph-chain.

This file proves the linear algebra of the fixed graph and transfer maps.
The geometric transfer identities, the identification of cohomological
summands, and Galois equivariance of the geometric maps are not asserted
without hypotheses. No new axioms are introduced.
-/

namespace PaperIIClean.Module6B

section Graph

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The involution exchanging the two summands using J and its inverse. -/
noncomputable def graphSwap (J : V ≃ₗ[K] W) (p : V × W) : V × W :=
  (J.symm p.2, J p.1)

theorem graphSwap_twice (J : V ≃ₗ[K] W) (p : V × W) :
    graphSwap J (graphSwap J p) = p := by
  apply Prod.ext
  · exact J.symm_apply_apply p.1
  · exact J.apply_symm_apply p.2

/-- Fixed pairs are precisely the graph of J. -/
theorem graph_fixed_iff (J : V ≃ₗ[K] W) (p : V × W) :
    graphSwap J p = p ↔ p.2 = J p.1 := by
  constructor
  · intro h
    exact (congrArg Prod.snd h).symm
  · intro h
    apply Prod.ext
    · change J.symm p.2 = p.1
      rw [h, J.symm_apply_apply]
    · exact h.symm

/-- The graph as a genuine linear subspace of the direct sum. -/
noncomputable def labelledGraph (J : V ≃ₗ[K] W) : Submodule K (V × W) where
  carrier := {p | p.2 = J p.1}
  zero_mem' := by
    change (0 : W) = J (0 : V)
    simp
  add_mem' := by
    intro a b ha hb
    change a.2 = J a.1 at ha
    change b.2 = J b.1 at hb
    change a.2 + b.2 = J (a.1 + b.1)
    rw [map_add, ha, hb]
  smul_mem' := by
    intro c a ha
    change a.2 = J a.1 at ha
    change c • a.2 = J (c • a.1)
    rw [map_smul, ha]

theorem mem_labelledGraph_iff_fixed (J : V ≃ₗ[K] W) (p : V × W) :
    p ∈ labelledGraph J ↔ graphSwap J p = p := by
  change p.2 = J p.1 ↔ graphSwap J p = p
  exact (graph_fixed_iff J p).symm

/-- The inverse of the manuscript's character projection: v ↦ (v,Jv). -/
noncomputable def graphEmbeddingEquiv (J : V ≃ₗ[K] W) : V ≃ₗ[K] labelledGraph J where
  toFun v := ⟨(v, J v), rfl⟩
  invFun p := p.val.1
  left_inv := by intro v; rfl
  right_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h : p.val.2 = J p.val.1 := p.property
      exact h.symm
  map_add' := by
    intro a b
    apply Subtype.ext
    change (a + b, J (a + b)) = (a + b, J a + J b)
    rw [map_add]
  map_smul' := by
    intro c a
    apply Subtype.ext
    change (c • a, J (c • a)) = (c • a, c • J a)
    rw [map_smul]

/-- Projection onto the first summand is a linear equivalence. -/
noncomputable def graphProjectionEquiv (J : V ≃ₗ[K] W) : labelledGraph J ≃ₗ[K] V :=
  (graphEmbeddingEquiv J).symm

theorem graph_projection_apply (J : V ≃ₗ[K] W) (p : labelledGraph J) :
    graphProjectionEquiv J p = p.val.1 := rfl

theorem graph_projection_inverse (J : V ≃ₗ[K] W) (v : V) :
    ((graphProjectionEquiv J).symm v).val = (v, J v) := rfl

/-- The graph is preserved by any pair of operators commuting with J. -/
theorem graph_preserved (J : V ≃ₗ[K] W)
    (A : V →ₗ[K] V) (B : W →ₗ[K] W)
    (hJ : ∀ v, B (J v) = J (A v))
    (p : V × W) (hp : p ∈ labelledGraph J) :
    (A p.1, B p.2) ∈ labelledGraph J := by
  change p.2 = J p.1 at hp
  change B p.2 = J (A p.1)
  rw [hp, hJ]

/-- The graph embedding intertwines commuting operators. -/
theorem graph_embedding_equivariant (J : V ≃ₗ[K] W)
    (A : V →ₗ[K] V) (B : W →ₗ[K] W)
    (hJ : ∀ v, B (J v) = J (A v)) (v : V) :
    ((graphEmbeddingEquiv J (A v)).val : V × W) = (A v, B (J v)) := by
  change (A v, J (A v)) = (A v, B (J v))
  rw [hJ]

/-- Projection intertwines the operators on the graph and first summand. -/
theorem graph_projection_equivariant (J : V ≃ₗ[K] W)
    (A : V →ₗ[K] V) (B : W →ₗ[K] W)
    (hJ : ∀ v, B (J v) = J (A v)) (p : labelledGraph J) :
    graphProjectionEquiv J
      ⟨(A p.val.1, B p.val.2), graph_preserved J A B hJ p.val p.property⟩ =
      A (graphProjectionEquiv J p) := rfl

end Graph

section Transfer

variable {K V W : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- q_* q^* = 2 implies injectivity of pullback in characteristic zero. -/
theorem transfer_pull_injective (pull : W →ₗ[K] V) (push : V →ₗ[K] W)
    (hpush : ∀ w, push (pull w) = (2 : K) • w) :
    Function.Injective pull := by
  intro a b hab
  have h := congrArg push hab
  simp only [hpush] at h
  have htwo : (2 : K) ≠ 0 := by norm_num
  calc
    a = (2 : K)⁻¹ • ((2 : K) • a) := by
      rw [smul_smul, inv_mul_cancel₀ htwo, one_smul]
    _ = (2 : K)⁻¹ • ((2 : K) • b) := by rw [h]
    _ = b := by rw [smul_smul, inv_mul_cancel₀ htwo, one_smul]

omit [CharZero K] in
/-- The two transfer identities force the image of pullback to be fixed. -/
theorem transfer_pull_fixed (pull : W →ₗ[K] V) (push : V →ₗ[K] W)
    (i : V →ₗ[K] V)
    (hpush : ∀ w, push (pull w) = (2 : K) • w)
    (hpull : ∀ v, pull (push v) = v + i v) (w : W) :
    i (pull w) = pull w := by
  have h : pull w + i (pull w) = pull w + pull w := by
    calc
      pull w + i (pull w) = pull (push (pull w)) := (hpull (pull w)).symm
      _ = pull ((2 : K) • w) := by rw [hpush]
      _ = pull w + pull w := by rw [map_smul, two_smul]
  exact add_left_cancel h

/-- The inverse on the invariant part is q_*/2. -/
theorem transfer_inverse_on_fixed (pull : W →ₗ[K] V) (push : V →ₗ[K] W)
    (i : V →ₗ[K] V) (hpull : ∀ v, pull (push v) = v + i v)
    (v : V) (hv : i v = v) :
    pull ((2 : K)⁻¹ • push v) = v := by
  have htwo : (2 : K) ≠ 0 := by norm_num
  rw [map_smul, hpull, hv, ← two_smul K v, smul_smul,
    inv_mul_cancel₀ htwo, one_smul]

/-- The image of q^* is precisely the invariant part, given transfer. -/
theorem transfer_range_iff_fixed (pull : W →ₗ[K] V) (push : V →ₗ[K] W)
    (i : V →ₗ[K] V)
    (hpush : ∀ w, push (pull w) = (2 : K) • w)
    (hpull : ∀ v, pull (push v) = v + i v) (v : V) :
    v ∈ LinearMap.range pull ↔ i v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    exact transfer_pull_fixed pull push i hpush hpull w
  · intro hv
    exact ⟨(2 : K)⁻¹ • push v, transfer_inverse_on_fixed pull push i hpull v hv⟩

/-- Fixed subspace of the involution (also defined for any linear operator). -/
noncomputable def transferFixed (i : V →ₗ[K] V) : Submodule K V where
  carrier := {v | i v = v}
  zero_mem' := by change i 0 = 0; simp
  add_mem' := by
    intro a b ha hb
    change i a = a at ha
    change i b = b at hb
    change i (a + b) = a + b
    rw [map_add, ha, hb]
  smul_mem' := by
    intro c a ha
    change i a = a at ha
    change i (c • a) = c • a
    rw [map_smul, ha]

/-- The first isomorphism in the labelled graph lemma, in abstract linear algebra. -/
noncomputable def transferEquiv (pull : W →ₗ[K] V) (push : V →ₗ[K] W)
    (i : V →ₗ[K] V)
    (hpush : ∀ w, push (pull w) = (2 : K) • w)
    (hpull : ∀ v, pull (push v) = v + i v) : W ≃ₗ[K] transferFixed i where
  toFun w := ⟨pull w, transfer_pull_fixed pull push i hpush hpull w⟩
  invFun v := (2 : K)⁻¹ • push v.val
  left_inv := by
    intro w
    change (2 : K)⁻¹ • push (pull w) = w
    have htwo : (2 : K) ≠ 0 := by norm_num
    rw [hpush, smul_smul, inv_mul_cancel₀ htwo, one_smul]
  right_inv := by
    intro v
    apply Subtype.ext
    exact transfer_inverse_on_fixed pull push i hpull v.val v.property
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add pull a b
  map_smul' := by
    intro c a
    apply Subtype.ext
    exact map_smul pull c a

/-- Pullback commutes with an operator whenever geometric equivariance is supplied. -/
theorem transfer_equivariant (pull : W →ₗ[K] V) (push : V →ₗ[K] W)
    (i : V →ₗ[K] V)
    (hpush : ∀ w, push (pull w) = (2 : K) • w)
    (hpull : ∀ v, pull (push v) = v + i v)
    (A : W →ₗ[K] W) (B : V →ₗ[K] V)
    (heq : ∀ w, pull (A w) = B (pull w)) (w : W) :
    (transferEquiv pull push i hpush hpull (A w)).val =
      B ((transferEquiv pull push i hpush hpull w).val) := by
  exact heq w

end Transfer

end PaperIIClean.Module6B

#print axioms PaperIIClean.Module6B.graphSwap_twice
#print axioms PaperIIClean.Module6B.graph_fixed_iff
#print axioms PaperIIClean.Module6B.mem_labelledGraph_iff_fixed
#print axioms PaperIIClean.Module6B.graphEmbeddingEquiv
#print axioms PaperIIClean.Module6B.graphProjectionEquiv
#print axioms PaperIIClean.Module6B.graph_projection_apply
#print axioms PaperIIClean.Module6B.graph_projection_inverse
#print axioms PaperIIClean.Module6B.graph_preserved
#print axioms PaperIIClean.Module6B.graph_embedding_equivariant
#print axioms PaperIIClean.Module6B.graph_projection_equivariant
#print axioms PaperIIClean.Module6B.transfer_pull_injective
#print axioms PaperIIClean.Module6B.transfer_pull_fixed
#print axioms PaperIIClean.Module6B.transfer_inverse_on_fixed
#print axioms PaperIIClean.Module6B.transfer_range_iff_fixed
#print axioms PaperIIClean.Module6B.transferEquiv
#print axioms PaperIIClean.Module6B.transfer_equivariant

/-! Module 55: construct the primitive projector by a Bezout identity
in the actual polynomial endomorphism algebra (prop:RM-algebraic,
lem:B-det). The primitive and old annihilating polynomials and the
geometric realization on a Jacobian are separate inputs. -/
namespace PaperIIClean.Module55
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Coprime old and new polynomials with vanishing product give a
polynomial projector whose range is the kernel of the new polynomial.
This is the CRT step on the actual endomorphism algebra. -/
theorem primitive_projector (T : Module.End K V) (P Q : Polynomial K)
    (hc : IsCoprime P Q) (hz : Polynomial.aeval T (P*Q) = 0) :
    ∃ e : Module.End K V, (∃ f : Polynomial K, e = Polynomial.aeval T f) ∧
      e*e = e ∧ e.range = (Polynomial.aeval T P).ker := by
  obtain ⟨a,b,hab⟩ := hc
  let ev : Polynomial K →ₐ[K] Module.End K V := Polynomial.aeval T
  let e := ev (b*Q)
  have hsum : ev (a*P) + e = 1 := by
    change ev (a*P) + ev (b*Q) = 1
    rw [← map_add,hab,map_one]
  have hz' : ev (P*Q) = 0 := hz
  have hzero : ev (a*P)*e = 0 := by
    change ev (a*P)*ev (b*Q) = 0
    rw [← map_mul,show (a*P)*(b*Q) = (a*b)*(P*Q) by ring,map_mul,hz',mul_zero]
  have hPe : ev P*e = 0 := by
    change ev P*ev (b*Q) = 0
    rw [← map_mul,show P*(b*Q) = b*(P*Q) by ring,map_mul,hz',mul_zero]
  have he : e*e = e := by
    have h := congrArg (fun z : Module.End K V => z*e) hsum
    rw [add_mul,hzero,zero_add,one_mul] at h
    exact h
  refine ⟨e,⟨b*Q,rfl⟩,he,?_⟩
  change e.range = (ev P).ker
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    change ev P (e w) = 0
    have h := congrArg (fun z : Module.End K V => z w) hPe
    exact h
  · intro hv
    change ev P v = 0 at hv
    refine ⟨v,?_⟩
    have h := congrArg (fun z : Module.End K V => z v) hsum
    change ev (a*P) v + e v = v at h
    rw [map_mul] at h
    change ev a (ev P v) + e v = v at h
    rw [hv,map_zero,zero_add] at h
    exact h

/-- A polynomial projector commutes with every linear endomorphism
commuting with its generator, stated as an explicit preservation
result for the image. -/
theorem projector_range_stable (e f : Module.End K V)
    (h : ∀ x, f (e x) = e (f x)) :
    ∀ v ∈ e.range, f v ∈ e.range := by
  rintro v ⟨w,rfl⟩
  exact ⟨f w,(h w).symm⟩

end PaperIIClean.Module55
#print axioms PaperIIClean.Module55.primitive_projector
#print axioms PaperIIClean.Module55.projector_range_stable


/-! Module 77: the actual direct-sum decomposition of the
coefficient-space model by a primitive projector. This does not
construct the primitive abelian subvariety of a Jacobian. -/
namespace PaperIIClean.Module77
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem projector_apply_twice (e : Module.End K V) (he : e*e = e) (x : V) :
    e (e x) = e x := congrArg (fun f : Module.End K V => f x) he

/-- The image of an idempotent consists exactly of its fixed vectors. -/
theorem projector_range_iff (e : Module.End K V) (he : e*e = e) (x : V) :
    x ∈ e.range ↔ e x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact projector_apply_twice e he y
  · intro h
    exact ⟨x,h⟩

/-- The idempotent splits the ambient vector space into its actual
image and kernel, rather than merely giving an equality of dimensions. -/
def projectorSplit (e : Module.End K V) (he : e*e = e) :
    V ≃ₗ[K] (e.range × e.ker) where
  toFun x := (⟨e x,⟨x,rfl⟩⟩,⟨x-e x,by
    change e (x-e x) = 0
    rw [map_sub,projector_apply_twice e he,sub_self]⟩)
  invFun y := (y.1 : V) + (y.2 : V)
  left_inv x := by
    change e x + (x-e x) = x
    abel
  right_inv y := by
    have h1 := (projector_range_iff e he (y.1 : V)).mp y.1.property
    have h2 : e (y.2 : V) = 0 := y.2.property
    apply Prod.ext
    · apply Subtype.ext
      change e ((y.1 : V)+(y.2 : V)) = (y.1 : V)
      rw [map_add,h1,h2,add_zero]
    · apply Subtype.ext
      change (y.1 : V)+(y.2 : V)-e ((y.1 : V)+(y.2 : V)) = (y.2 : V)
      rw [map_add,h1,h2,add_zero]
      abel
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      exact map_add e x y
    · apply Subtype.ext
      change x+y-e (x+y) = (x-e x)+(y-e y)
      rw [map_add]
      abel
  map_smul' a x := by
    apply Prod.ext
    · apply Subtype.ext
      exact map_smul e a x
    · apply Subtype.ext
      change a • x-e (a • x) = a • (x-e x)
      rw [map_smul,smul_sub]

theorem projector_kernel_stable (e f : Module.End K V)
    (h : ∀ x, f (e x) = e (f x)) (v : V) (hv : v ∈ e.ker) :
    f v ∈ e.ker := by
  change e v = 0 at hv
  change e (f v) = 0
  rw [← h,hv,map_zero]

/-- A primitive polynomial projector therefore supplies a splitting
of the ambient cohomology model with its new summand in the first factor. -/
theorem primitive_split (T : Module.End K V) (P Q : Polynomial K)
    (hc : IsCoprime P Q) (hz : Polynomial.aeval T (P*Q) = 0) :
    ∃ e : Module.End K V, (∃ f : Polynomial K, e = Polynomial.aeval T f) ∧
      e*e = e ∧ e.range = (Polynomial.aeval T P).ker ∧
      Nonempty (V ≃ₗ[K] (e.range × e.ker)) := by
  obtain ⟨e,hf,he,hr⟩ := Module55.primitive_projector T P Q hc hz
  exact ⟨e,hf,he,hr,⟨projectorSplit e he⟩⟩

end PaperIIClean.Module77
#print axioms PaperIIClean.Module77.projectorSplit
#print axioms PaperIIClean.Module77.projector_kernel_stable
#print axioms PaperIIClean.Module77.primitive_split

/-! Explicit composite in lem:labelled-graph. The maps are actual linear
maps; the geometric transfer identities and equivariance are still inputs. -/
namespace PaperIIClean.Module6B

section LabelledTransfer

variable {K V W Z : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

omit [CharZero K] in
/-- Pullback lands in the labelled graph, by the two transfer identities. -/
theorem labelled_pull_graph (J : V ≃ₗ[K] W)
    (pull : Z →ₗ[K] (V × W)) (push : (V × W) →ₗ[K] Z)
    (hpush : ∀ z, push (pull z) = (2 : K) • z)
    (hpull : ∀ u, pull (push u) = u + graphSwap J u) (z : Z) :
    (pull z).2 = J (pull z).1 := by
  have h : pull z + graphSwap J (pull z) = pull z + pull z := by
    calc
      pull z + graphSwap J (pull z) = pull (push (pull z)) := (hpull (pull z)).symm
      _ = pull ((2 : K) • z) := by rw [hpush]
      _ = pull z + pull z := by rw [map_smul, two_smul]
  exact (graph_fixed_iff J (pull z)).mp (add_left_cancel h)

/-- The actual composite of pullback and first-character projection,
with inverse given by the graph embedding followed by half the pushforward. -/
noncomputable def labelledTransferEquiv (J : V ≃ₗ[K] W)
    (pull : Z →ₗ[K] (V × W)) (push : (V × W) →ₗ[K] Z)
    (hpush : ∀ z, push (pull z) = (2 : K) • z)
    (hpull : ∀ u, pull (push u) = u + graphSwap J u) : Z ≃ₗ[K] V where
  toFun z := (pull z).1
  invFun v := (2 : K)⁻¹ • push (v, J v)
  left_inv := by
    intro z
    have hpair : ((pull z).1, J (pull z).1) = pull z :=
      Prod.ext rfl (labelled_pull_graph J pull push hpush hpull z).symm
    change (2 : K)⁻¹ • push ((pull z).1, J (pull z).1) = z
    have htwo : (2 : K) ≠ 0 := by norm_num
    rw [hpair, hpush, smul_smul, inv_mul_cancel₀ htwo, one_smul]
  right_inv := by
    intro v
    have htwo : (2 : K) ≠ 0 := by norm_num
    have hs : graphSwap J (v, J v) = (v, J v) :=
      (graph_fixed_iff J (v, J v)).mpr rfl
    have h : pull ((2 : K)⁻¹ • push (v, J v)) = (v, J v) := by
      rw [map_smul, hpull, hs, ← two_smul K (v, J v), smul_smul,
        inv_mul_cancel₀ htwo, one_smul]
    exact congrArg Prod.fst h
  map_add' := by
    intro x y
    exact congrArg Prod.fst (map_add pull x y)
  map_smul' := by
    intro c x
    exact congrArg Prod.fst (map_smul pull c x)

/-- Equivariance of the composite for any compatible family of actions. -/
theorem labelledTransfer_equivariant {G : Type*} (J : V ≃ₗ[K] W)
    (pull : Z →ₗ[K] (V × W)) (push : (V × W) →ₗ[K] Z)
    (hpush : ∀ z, push (pull z) = (2 : K) • z)
    (hpull : ∀ u, pull (push u) = u + graphSwap J u)
    (A : G → Z →ₗ[K] Z) (B : G → V →ₗ[K] V) (C : G → W →ₗ[K] W)
    (heq : ∀ g z, pull (A g z) = (B g (pull z).1, C g (pull z).2))
    (g : G) (z : Z) :
    labelledTransferEquiv J pull push hpush hpull (A g z) =
      B g (labelledTransferEquiv J pull push hpush hpull z) := by
  exact congrArg Prod.fst (heq g z)

end LabelledTransfer
end PaperIIClean.Module6B

#print axioms PaperIIClean.Module6B.labelled_pull_graph
#print axioms PaperIIClean.Module6B.labelledTransferEquiv
#print axioms PaperIIClean.Module6B.labelledTransfer_equivariant

/-! Manuscript lem:labelled-graph: construct both arrows in the
labelled cohomology chain, and prove equivariance of each arrow
on genuine linear representations. Transfer identities and the
geometric identification of the labelled spaces are explicit inputs. -/
namespace PaperIIClean.Manuscript.LabelledGraph
open Module6B
noncomputable section
variable {K G V W Z : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

theorem labelled_graph_chain (J : V ≃ₗ[K] W)
    (pull : Z →ₗ[K] (V × W)) (push : (V × W) →ₗ[K] Z)
    (hpush : ∀ z, push (pull z) = (2 : K) • z)
    (hpull : ∀ u, pull (push u) = u + graphSwap J u)
    (A : Representation K G Z) (B : Representation K G V)
    (C : Representation K G W)
    (hJ : ∀ g v, C g (J v) = J (B g v))
    (heq : ∀ g z, pull (A g z) = (B g (pull z).1, C g (pull z).2)) :
    ∃ e₁ : Z ≃ₗ[K] labelledGraph J, ∃ e₂ : labelledGraph J ≃ₗ[K] V,
      (∀ z, (e₁ z).val = pull z) ∧
      (∀ v, e₂ v = v.val.1) ∧
      (∀ g z, (e₁ (A g z)).val = (B g (e₁ z).val.1,C g (e₁ z).val.2)) ∧
      (∀ (g : G) (v : labelledGraph J),
        e₂ ⟨(B g v.val.1,C g v.val.2),
          graph_preserved J (B g) (C g) (hJ g) v.val v.property⟩ =
          B g (e₂ v)) := by
  let e := labelledTransferEquiv J pull push hpush hpull
  let e₁ := e.trans (graphEmbeddingEquiv J)
  let e₂ := graphProjectionEquiv J
  have hp : ∀ z : Z, (e₁ z).val = pull z := by
    intro z
    change ((pull z).1,J (pull z).1) = pull z
    exact Prod.ext rfl (labelled_pull_graph J pull push hpush hpull z).symm
  refine ⟨e₁,e₂,hp,?_,?_,?_⟩
  · intro v
    rfl
  · intro g z
    rw [hp,hp]
    exact heq g z
  · intro g v
    exact graph_projection_equivariant J (B g) (C g) (hJ g) v

end
end PaperIIClean.Manuscript.LabelledGraph
#print axioms PaperIIClean.Manuscript.LabelledGraph.labelled_graph_chain

/-! prop:RM-algebraic: the algebraic identities for the quotient
correspondence. The geometric identities for pullback, pushforward
and the deck involution are explicit inputs. -/
namespace PaperIIClean.Manuscript.RealMultiplication
variable {K V Z : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

theorem symmetric_deck_commutes (s i : V ≃ₗ[K] V)
    (h : ∀ v, i (s v) = s.symm (i v)) :
    ∀ v, i (s v+s.symm v) = s (i v)+s.symm (i v) := by
  intro v
  have hi : i (s.symm v) = s (i v) := by
    have he := h (s.symm v)
    rw [s.apply_symm_apply] at he
    have hh := congrArg s he
    rw [s.apply_symm_apply] at hh
    exact hh.symm
  rw [map_add,h,hi,add_comm]

theorem quotient_correspondence
    (s i : V ≃ₗ[K] V)
    (pull : Z →ₗ[K] V) (push : V →ₗ[K] Z)
    (h : ∀ v, i (s v) = s.symm (i v))
    (hpush : ∀ z, push (pull z) = (2 : K) • z)
    (hpull : ∀ v, pull (push v) = v+i v) :
    ∀ z, pull (push (s (pull z))) = s (pull z)+s.symm (pull z) := by
  intro z
  have hf := Module6B.transfer_pull_fixed pull push i.toLinearMap hpush hpull z
  change i (pull z) = pull z at hf
  rw [hpull,h,hf]

/-- In a faithful linear action, the symmetric deck correspondence has
the same operator on the quotient as its descended action. -/
theorem quotient_correspondence_unique
    (s i : V ≃ₗ[K] V)
    (pull : Z →ₗ[K] V) (push : V →ₗ[K] Z)
    (h : ∀ v, i (s v) = s.symm (i v))
    (hpush : ∀ z, push (pull z) = (2 : K) • z)
    (hpull : ∀ v, pull (push v) = v+i v)
    (T : Z →ₗ[K] Z) (hT : ∀ z, pull (T z) = s (pull z)+s.symm (pull z)) :
    T = push.comp (s.toLinearMap.comp pull) := by
  apply LinearMap.ext
  intro z
  apply Module6B.transfer_pull_injective pull push hpush
  exact (hT z).trans (quotient_correspondence s i pull push h hpush hpull z).symm

end PaperIIClean.Manuscript.RealMultiplication
#print axioms PaperIIClean.Manuscript.RealMultiplication.symmetric_deck_commutes
#print axioms PaperIIClean.Manuscript.RealMultiplication.quotient_correspondence_unique


/-! Priority group B, manuscript #18: derive equivariance of the
pushforward from pullback equivariance, the involution on the paired
character spaces, and the two transfer identities. The identification
with geometric cohomology remains a separate obligation. -/
namespace PaperIIClean.Manuscript.LabelledGraph
open Module6B
variable {K G V W Z : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

theorem labelled_pushforward_equivariant (J : V ≃ₗ[K] W)
    (pull : Z →ₗ[K] (V × W)) (push : (V × W) →ₗ[K] Z)
    (hpush : ∀ z, push (pull z) = (2 : K) • z)
    (hpull : ∀ u, pull (push u) = u + graphSwap J u)
    (A : Representation K G Z) (B : Representation K G V)
    (C : Representation K G W)
    (hJ : ∀ g v, C g (J v) = J (B g v))
    (heq : ∀ g z, pull (A g z) = (B g (pull z).1, C g (pull z).2))
    (g : G) (u : V × W) :
    push (B g u.1, C g u.2) = A g (push u) := by
  have hJs : J.symm (C g u.2) = B g (J.symm u.2) := by
    apply J.injective
    rw [J.apply_symm_apply, ← hJ, J.apply_symm_apply]
  apply transfer_pull_injective pull push hpush
  rw [hpull, heq, hpull]
  apply Prod.ext
  · change B g u.1 + J.symm (C g u.2) = B g (u.1 + J.symm u.2)
    rw [hJs, map_add]
  · change C g u.2 + J (B g u.1) = C g (u.2 + J u.1)
    rw [← hJ g u.1, map_add]

end PaperIIClean.Manuscript.LabelledGraph
#print axioms PaperIIClean.Manuscript.LabelledGraph.labelled_pushforward_equivariant

/-! Lemma #18: the deck inversion relation actually interchanges
opposite eigenvalues. No geometric cohomology or comparison map
is constructed in this linear-algebra lemma. -/
namespace PaperIIClean.Manuscript.LabelledGraph
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem inverse_deck_eigenvalue (s : V ≃ₗ[K] V)
    (a : K) (ha : a ≠ 0) (v : V) (hv : s v = a • v) :
    s.symm v = a⁻¹ • v := by
  apply s.injective
  rw [s.apply_symm_apply,map_smul,hv,smul_smul,inv_mul_cancel₀ ha,one_smul]

theorem involution_swaps_deck_eigenvalues (s i : V ≃ₗ[K] V)
    (hconj : ∀ v, i (s v) = s.symm (i v))
    (a : K) (ha : a ≠ 0) (v : V) (hv : s v = a • v) :
    s (i v) = a⁻¹ • i v := by
  have hi : s.symm (i v) = a • i v := by
    rw [← hconj,hv,map_smul]
  simpa only [LinearEquiv.symm_symm] using inverse_deck_eigenvalue s.symm a ha (i v) hi

end PaperIIClean.Manuscript.LabelledGraph
#print axioms PaperIIClean.Manuscript.LabelledGraph.inverse_deck_eigenvalue
#print axioms PaperIIClean.Manuscript.LabelledGraph.involution_swaps_deck_eigenvalues


/-! #18: construct the inverse-character eigenspace equivalence
from the actual linear involution. This avoids assuming an arbitrary
isomorphism J between the two eigenspaces. -/
namespace PaperIIClean.Manuscript.LabelledGraph
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def deckEigenSpace (s : V ≃ₗ[K] V) (a : K) : Submodule K V where
  carrier := {v | s v = a • v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change s x = a • x at hx
    change s y = a • y at hy
    change s (x+y) = a • (x+y)
    rw [map_add,hx,hy,smul_add]
  smul_mem' := by
    intro c x hx
    change s x = a • x at hx
    change s (c • x) = a • (c • x)
    rw [map_smul,hx,smul_smul,smul_smul,mul_comm c a]

def deckOppositeEquiv (s i : V ≃ₗ[K] V)
    (hi : ∀ v, i (i v) = v)
    (hconj : ∀ v, i (s v) = s.symm (i v))
    (a : K) (ha : a ≠ 0) :
    deckEigenSpace s a ≃ₗ[K] deckEigenSpace s a⁻¹ where
  toFun x := ⟨i x.val, involution_swaps_deck_eigenvalues s i hconj a ha x.val x.property⟩
  invFun x := ⟨i x.val, by
    change s (i x.val) = a • i x.val
    simpa only [inv_inv] using
      involution_swaps_deck_eigenvalues s i hconj a⁻¹ (inv_ne_zero ha) x.val x.property⟩
  left_inv x := Subtype.ext (hi x.val)
  right_inv x := Subtype.ext (hi x.val)
  map_add' x y := Subtype.ext (map_add i x.val y.val)
  map_smul' c x := Subtype.ext (map_smul i c x.val)

end PaperIIClean.Manuscript.LabelledGraph
#print axioms PaperIIClean.Manuscript.LabelledGraph.deckEigenSpace
#print axioms PaperIIClean.Manuscript.LabelledGraph.deckOppositeEquiv


/-! #18: the actual opposite-deck eigenspace map commutes with the
ambient Galois operators, restricted to the two eigenspaces. -/
namespace PaperIIClean.Manuscript.LabelledGraph
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def deckEigenOperator (s : V ≃ₗ[K] V) (a : K) (g : V →ₗ[K] V)
    (hg : ∀ v, s (g v) = g (s v)) :
    deckEigenSpace s a →ₗ[K] deckEigenSpace s a where
  toFun x := ⟨g x.val, by
    change s (g x.val) = a • g x.val
    have hx : s x.val = a • x.val := x.property
    rw [hg,hx,map_smul]⟩
  map_add' x y := Subtype.ext (map_add g x.val y.val)
  map_smul' c x := Subtype.ext (map_smul g c x.val)

theorem deckOppositeEquiv_intertwines
    (s i : V ≃ₗ[K] V) (hi : ∀ v, i (i v) = v)
    (hconj : ∀ v, i (s v) = s.symm (i v))
    (a : K) (ha : a ≠ 0) (g : V →ₗ[K] V)
    (hs : ∀ v, s (g v) = g (s v))
    (hig : ∀ v, i (g v) = g (i v)) (x : deckEigenSpace s a) :
    deckOppositeEquiv s i hi hconj a ha (deckEigenOperator s a g hs x) =
      deckEigenOperator s a⁻¹ g hs (deckOppositeEquiv s i hi hconj a ha x) := by
  apply Subtype.ext
  exact hig x.val

end PaperIIClean.Manuscript.LabelledGraph
#print axioms PaperIIClean.Manuscript.LabelledGraph.deckEigenOperator
#print axioms PaperIIClean.Manuscript.LabelledGraph.deckOppositeEquiv_intertwines
