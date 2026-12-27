import Prop15FixedTrace
import Mathlib.Algebra.Group.Subgroup.Ker
/- Transfer on invariant rational functions, with the actual old-level
embedding. No assertion on the Picard functor is made in this module. -/
namespace PaperIIExternal.NormalizedEuler
open Polynomial
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (n p : ℕ)
local notation "F" => EulerField K xi n
local notation "E" => EulerField K xi (n*p)
local notation "U" => uCoordinate K xi (n*p)
variable [Fact (Irreducible (kummerPolynomial K xi n))]
  [Fact (Irreducible (kummerPolynomial K xi (n*p)))]


set_option maxHeartbeats 5000000
variable (z : K) (hz : IsPrimitiveRoot z p)
include hz


def oldTrace (y : E) : F :=
  Classical.choose (cyclicSum_in_old K xi n p z hz y)

theorem oldPull_trace (y : E) :
    oldPull K xi n p (oldTrace K xi n p z hz y) = cyclicSum K xi n p z hz y :=
  Classical.choose_spec (cyclicSum_in_old K xi n p z hz y)

theorem trace_pull (a : F) :
    oldTrace K xi n p z hz (oldPull K xi n p a) = (p : F) * a := by
  apply (show Function.Injective (oldPull K xi n p) from (oldPull K xi n p).injective)
  rw [oldPull_trace, cyclicSum_oldPull, map_mul, map_natCast]

theorem trace_inversion (hn : n ≠ 0) (hp : p ≠ 0) (hx : xi ≠ 0) (y : E) :
    oldTrace K xi n p z hz (inversionHom K xi (n*p) hx y) =
    inversionHom K xi n hx (oldTrace K xi n p z hz y) := by
  apply (show Function.Injective (oldPull K xi n p) from (oldPull K xi n p).injective)
  have e := DFunLike.congr_fun (oldPull_inversion K xi n p hx) (oldTrace K xi n p z hz y)
  simp only [AlgHom.comp_apply] at e
  rw [← e,oldPull_trace,oldPull_trace,cyclicSum_inversion K xi n p z hz hn hp hx]

theorem trace_projection (a : F) (y : E) :
    oldTrace K xi n p z hz (oldPull K xi n p a * y) =
      a * oldTrace K xi n p z hz y := by
  apply (show Function.Injective (oldPull K xi n p) from (oldPull K xi n p).injective)
  rw [oldPull_trace, map_mul, oldPull_trace]
  simp only [cyclicSum, map_mul, deck_oldPull K xi n p z hz, Finset.mul_sum]

theorem invariant_old_new [CharZero K] (hn : n ≠ 0) (hp : p ≠ 0)
    (hx : xi ≠ 0) (y : E) (hy : inversionHom K xi (n*p) hx y = y) :
    ∃! a : F, inversionHom K xi n hx a = a ∧
      inversionHom K xi (n*p) hx (y - oldPull K xi n p a) = y - oldPull K xi n p a ∧
      oldTrace K xi n p z hz (y - oldPull K xi n p a) = 0 := by
  have hF : (p : F) ≠ 0 := by
    intro h
    apply (Nat.cast_ne_zero.mpr hp : (p : K) ≠ 0)
    exact (algebraMap K F).injective (by rw [map_natCast,h,map_zero])
  have sub (a : F) : oldTrace K xi n p z hz (y - oldPull K xi n p a) =
      oldTrace K xi n p z hz y - (p : F) * a := by
    apply (show Function.Injective (oldPull K xi n p) from (oldPull K xi n p).injective)
    rw [oldPull_trace, map_sub, oldPull_trace, map_mul, map_natCast]
    have e := cyclicSum_oldPull K xi n p z hz a
    simp only [cyclicSum, map_sub, Finset.sum_sub_distrib] at e ⊢
    rw [e]
  let a := oldTrace K xi n p z hz y / (p : F)
  have ha : inversionHom K xi n hx a = a := by
    unfold a
    rw [map_div₀, map_natCast, ← trace_inversion K xi n p z hz hn hp hx,hy]
  refine ⟨a,⟨ha,?_,?_⟩,?_⟩
  · rw [map_sub,hy,(oldPull_fixed_iff K xi n p hx a).mpr ha]
  · rw [sub]
    unfold a
    rw [mul_div_cancel₀ _ hF, sub_self]
  · intro b hb
    have e := hb.2.2
    rw [sub, sub_eq_zero] at e
    exact (eq_div_iff hF).mpr ((mul_comm b (p : F)).trans e.symm)
/-- Joint invariants on the Euler field are exactly the image
of the old Dickson fixed field. -/
theorem joint_invariants [CharZero K] (hp : 0 < p) (hx : xi ≠ 0) (y : E) :
    ((∀ j : ℕ, deckHom K xi (n*p) (z^j) (cyclic_power K n p z j hz) y = y) ∧
      inversionHom K xi (n*p) hx y = y) ↔
      ∃! b : F, inversionHom K xi n hx b = b ∧ oldPull K xi n p b = y := by
  rw [cyclic_invariants_eq_old K xi n p z hz hp y]
  constructor
  · rintro ⟨⟨b,rfl⟩,h⟩
    exact ⟨b,⟨(oldPull_fixed_iff K xi n p hx b).mp h,rfl⟩,
      fun a ha => (oldPull K xi n p).injective ha.2⟩
  · rintro ⟨b,⟨hb,rfl⟩,_⟩
    exact ⟨⟨b,rfl⟩,(oldPull_fixed_iff K xi n p hx b).mpr hb⟩

/-- The cyclic and quadratic transfers commute on rational functions. -/
theorem trace_quadratic_square (hn : n ≠ 0) (hp : p ≠ 0) (hx : xi ≠ 0) (y : E) :
    oldTrace K xi n p z hz (y + inversionHom K xi (n*p) hx y) =
      oldTrace K xi n p z hz y + inversionHom K xi n hx (oldTrace K xi n p z hz y) := by
  rw [← trace_inversion K xi n p z hz hn hp hx]
  apply (show Function.Injective (oldPull K xi n p) from (oldPull K xi n p).injective)
  rw [map_add,oldPull_trace,oldPull_trace,oldPull_trace]
  simp only [cyclicSum,map_add,Finset.sum_add_distrib]

omit hz in
theorem dickson_quadratic_transfer [CharZero K] (k : ℕ)
    [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))] (hx : xi ≠ 0) :
    let u := uCoordinate K xi (2*k+1)
    let v := eulerHyperellipticV K xi (2*k+1)
    let S := IntermediateField.adjoin K
      ({PaperIIExternal.DicksonQuotient.quotientZ u,
        PaperIIExternal.DicksonQuotient.quotientW u v k} : Set (EulerField K xi (2*k+1)))
    let i := inversionHom K xi (2*k+1) hx
    ∃ tr : EulerField K xi (2*k+1) →ₗ[K] S,
      (∀ y, S.val (tr y) = y + i y) ∧ (∀ x : S, tr (S.val x) = x + x) ∧
      (∀ y, tr (i y) = tr y) := by
  intro u v S i
  have fixed (y : EulerField K xi (2*k+1)) : i y = y ↔ y ∈ S :=
    (actual_euler_fixed_field K xi k hx).2.1 y
  have sq (y : EulerField K xi (2*k+1)) : i (i y) = y :=
    DFunLike.congr_fun (inversionHom_square K xi (2*k+1) hx) y
  let tr : EulerField K xi (2*k+1) →ₗ[K] S :=
    { toFun := fun y => ⟨y + i y, (fixed _).mp (by rw [map_add,sq,add_comm (i y) y])⟩
      map_add' := by
        intro y w
        apply Subtype.ext
        change y + w + i (y+w) = (y + i y) + (w + i w)
        rw [map_add]
        abel
      map_smul' := by
        intro a y
        apply Subtype.ext
        change a • y + i (a • y) = a • (y + i y)
        rw [map_smul,smul_add] }
  refine ⟨tr,fun _ => rfl,?_,?_⟩
  · intro x
    apply Subtype.ext
    change x.val + i x.val = x.val + x.val
    rw [(fixed x.val).mpr x.property]
  · intro y
    apply Subtype.ext
    change i y + i (i y) = y + i y
    rw [sq,add_comm (i y) y]

omit hz in
/-- The fixed-field description gives the universal factorization of
every invariant field embedding through the actual Dickson coordinates.
This is the contravariant field-level input to the projective quotient. -/
theorem dickson_fixed_field_factorization [CharZero K] (k : ℕ)
    [Fact (Irreducible (kummerPolynomial K xi (2*k+1)))] (hx : xi ≠ 0)
    (A : Type u) [Field A] [Algebra K A]
    (f : A →ₐ[K] EulerField K xi (2*k+1))
    (hf : ∀ a, inversionHom K xi (2*k+1) hx (f a) = f a) :
    let uCoord := uCoordinate K xi (2*k+1)
    let vCoord := eulerHyperellipticV K xi (2*k+1)
    let S := IntermediateField.adjoin K
      ({PaperIIExternal.DicksonQuotient.quotientZ uCoord,
        PaperIIExternal.DicksonQuotient.quotientW uCoord vCoord k} :
          Set (EulerField K xi (2*k+1)))
    ∃! g : A →ₐ[K] S, ∀ a, S.val (g a) = f a := by
  intro uCoord vCoord S
  have mem (a : A) : f a ∈ S :=
    ((actual_euler_fixed_field K xi k hx).2.1 (f a)).mp (hf a)
  let g : A →ₐ[K] S :=
    { toFun := fun a => ⟨f a, mem a⟩
      map_one' := by
        apply Subtype.ext
        exact f.map_one
      map_mul' := by
        intro a b
        apply Subtype.ext
        exact f.map_mul a b
      map_zero' := by
        apply Subtype.ext
        exact f.map_zero
      map_add' := by
        intro a b
        apply Subtype.ext
        exact f.map_add a b
      commutes' := by
        intro a
        apply Subtype.ext
        exact f.commutes a }
  refine ⟨g, fun _ => rfl, ?_⟩
  intro h hh
  apply AlgHom.ext
  intro a
  apply Subtype.ext
  exact hh a

end
end PaperIIExternal.NormalizedEuler
#print axioms PaperIIExternal.NormalizedEuler.oldTrace
#print axioms PaperIIExternal.NormalizedEuler.oldPull_trace
#print axioms PaperIIExternal.NormalizedEuler.trace_pull
#print axioms PaperIIExternal.NormalizedEuler.trace_inversion
#print axioms PaperIIExternal.NormalizedEuler.trace_projection
#print axioms PaperIIExternal.NormalizedEuler.invariant_old_new
#print axioms PaperIIExternal.NormalizedEuler.joint_invariants
#print axioms PaperIIExternal.NormalizedEuler.trace_quadratic_square
#print axioms PaperIIExternal.NormalizedEuler.dickson_quadratic_transfer
#print axioms PaperIIExternal.NormalizedEuler.dickson_fixed_field_factorization

namespace PaperIIExternal.QuadraticTransfer
variable {X Y J B : Type*} [AddCommGroup J] [AddCommGroup B]

/-- The orbit sum is well defined on quotient points. At a fixed
point the summand is counted twice, as required for ramification. -/
theorem orbit_sum_descends (q : X → Y) (ι : X → X) (sur : Function.Surjective q)
    (sq : Function.Involutive ι)
    (fibres : ∀ x y, q y = q x → y = x ∨ y = ι x) (a : X → J) :
    ∃ f : Y → J, (∀ x, f (q x) = a x + a (ι x)) ∧
      ∀ x, ι x = x → f (q x) = a x + a x := by
  choose r hr using sur
  let f := fun y => a (r y) + a (ι (r y))
  have h (x : X) : f (q x) = a x + a (ι x) := by
    unfold f
    rcases fibres x (r (q x)) (hr (q x)) with e | e
    · rw [e]
    · rw [e,sq x,add_comm]
  exact ⟨f,h,fun x hx => by rw [h,hx]⟩

/-- Descent from degree-zero point differences to the two Jacobian
group identities. The point maps, generation and their compatibility
with geometric pullback and norm must be supplied by the Picard model. -/
theorem transfer_on_degree_zero (q : X → Y) (ι : X → X) (sur : Function.Surjective q)
    (fixed : ∀ x, q (ι x) = q x)
    (a : X → J) (b : Y → B) (f : Y → J)
    (fibre : ∀ x, f (q x) = a x + a (ι x))
    (genJ : AddSubgroup.closure {v | ∃ x y, a x - a y = v} = ⊤)
    (genB : AddSubgroup.closure {v | ∃ x y, b x - b y = v} = ⊤)
    (push : J →+ B) (pull : B →+ J) (inv : J →+ J)
    (normPt : ∀ x y, push (a x - a y) = b (q x) - b (q y))
    (pullPt : ∀ x y, pull (b x - b y) = f x - f y)
    (invPt : ∀ x y, inv (a x - a y) = a (ι x) - a (ι y)) :
    pull.comp push = AddMonoidHom.id J + inv ∧
    push.comp pull = AddMonoidHom.id B + AddMonoidHom.id B ∧
    push.comp inv = push := by
  have h : pull.comp push = AddMonoidHom.id J + inv := by
    apply AddMonoidHom.eq_of_eqOn_dense genJ
    rintro _ ⟨x,y,rfl⟩
    change pull (push (a x - a y)) = (a x - a y) + inv (a x - a y)
    rw [normPt,pullPt,fibre,fibre,invPt]
    abel
  have e : push.comp inv = push := by
    apply AddMonoidHom.eq_of_eqOn_dense genJ
    rintro _ ⟨x,y,rfl⟩
    change push (inv (a x - a y)) = push (a x - a y)
    rw [invPt,normPt,normPt,fixed,fixed]
  refine ⟨h,?_,e⟩
  apply AddMonoidHom.eq_of_eqOn_dense genB
  rintro _ ⟨x,y,rfl⟩
  obtain ⟨u,rfl⟩ := sur x
  obtain ⟨v,rfl⟩ := sur y
  rw [← normPt u v]
  let t := a u - a v
  change push (pull (push t)) = push t + push t
  have ht : pull (push t) = t + inv t := DFunLike.congr_fun h t
  have et : push (inv t) = push t := DFunLike.congr_fun e t
  rw [ht,map_add,et]

end PaperIIExternal.QuadraticTransfer
#print axioms PaperIIExternal.QuadraticTransfer.orbit_sum_descends
#print axioms PaperIIExternal.QuadraticTransfer.transfer_on_degree_zero
