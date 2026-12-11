import Mathlib

/-! Lightweight candidates serving Proposition 15. The first part
computes the cleared primitive projector on additive groups once the
norm-pullback identity is established. The second proves that the exact
Euler involution preserves its defining relation. Neither part asserts
the missing scheme-theoretic realization. -/
namespace PaperIIExternal.Prop15Algebra

section Projector
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def clearedPrimitive (q : A →+ B) (p : B →+ A) (d : ℕ) : A →+ A where
  toFun a := d • a - p (q a)
  map_zero' := by simp
  map_add' a b := by
    simp only [nsmul_add, map_add]
    abel

theorem norm_clearedPrimitive (q : A →+ B) (p : B →+ A) (d : ℕ)
    (h : ∀ b : B, q (p b) = d • b) (a : A) :
    q (clearedPrimitive q p d a) = 0 := by
  change q (d • a - p (q a)) = 0
  rw [map_sub, map_nsmul, h, sub_self]

theorem clearedPrimitive_on_kernel (q : A →+ B) (p : B →+ A) (d : ℕ)
    (a : A) (ha : q a = 0) :
    clearedPrimitive q p d a = d • a := by
  change d • a - p (q a) = d • a
  rw [ha, map_zero, sub_zero]

theorem clearedPrimitive_square (q : A →+ B) (p : B →+ A) (d : ℕ)
    (h : ∀ b : B, q (p b) = d • b) (a : A) :
    clearedPrimitive q p d (clearedPrimitive q p d a) =
      d • clearedPrimitive q p d a :=
  clearedPrimitive_on_kernel q p d _ (norm_clearedPrimitive q p d h a)

end Projector

section Euler
variable {E : Type*} [Field E]

theorem euler_relation_under_involution (xi x U : E) (N : ℕ)
    (hxi : xi ≠ 0) (hx : x ≠ 0) (hU : U ≠ 0)
    (h : xi*x^2-(1+U^N)*x+U^N=0) :
    xi*((xi*x)⁻¹)^2-(1+(U⁻¹)^N)*(xi*x)⁻¹+(U⁻¹)^N=0 := by
  have hp : U^N ≠ 0 := pow_ne_zero N hU
  calc
    xi*((xi*x)⁻¹)^2-(1+(U⁻¹)^N)*(xi*x)⁻¹+(U⁻¹)^N =
        (xi*x^2-(1+U^N)*x+U^N)/(xi*x^2*U^N) := by
          have hpow : (U⁻¹)^N = (U^N)⁻¹ := inv_pow U N
          simp only [hpow, inv_pow]
          field_simp [hxi,hx,hp]
          <;> ring
    _ = 0 := by rw [h,zero_div]

theorem euler_involution_twice_x (xi x : E) (hxi : xi ≠ 0) (hx : x ≠ 0) :
    (xi*(xi*x)⁻¹)⁻¹ = x := by
  field_simp [hxi,hx]
  <;> ring

end Euler
end PaperIIExternal.Prop15Algebra
#print axioms PaperIIExternal.Prop15Algebra.clearedPrimitive
#print axioms PaperIIExternal.Prop15Algebra.norm_clearedPrimitive
#print axioms PaperIIExternal.Prop15Algebra.clearedPrimitive_on_kernel
#print axioms PaperIIExternal.Prop15Algebra.clearedPrimitive_square
#print axioms PaperIIExternal.Prop15Algebra.euler_relation_under_involution
#print axioms PaperIIExternal.Prop15Algebra.euler_involution_twice_x
