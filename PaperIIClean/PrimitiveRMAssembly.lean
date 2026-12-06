import PaperIIClean.ActualPrimitiveFactor
import PaperIIClean.ActualRMIdentification
import PaperIIClean.LabelledGraphTransfer

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open scoped TensorProduct

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
noncomputable section
set_option maxHeartbeats 16000000

section PolynomialTransfer
variable {F X W : Type*} [Field F] [AddCommGroup X] [AddCommGroup W]
  [Module F X] [Module F W]

/-- Intertwining the actual deck generators implies intertwining every
polynomial in the generators. No annihilation or polynomial compatibility
hypothesis is used. -/
theorem polynomial_intertwines (i : X →ₗ[F] W)
    (S : Module.End F X) (T : Module.End F W)
    (h : ∀ x, i (S x) = T (i x)) (P : Polynomial F) (x : X) :
    i (Polynomial.aeval S P x) = Polynomial.aeval T P (i x) := by
  change i (P.eval₂ (algebraMap F (Module.End F X)) S x) =
    P.eval₂ (algebraMap F (Module.End F W)) T (i x)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add]
    simp only [LinearMap.add_apply, map_add, hP, hQ]
  | monomial n a =>
    have hp (n : ℕ) (y : X) : i ((S^n) y) = (T^n) (i y) := by
      induction n generalizing y with
      | zero => simp
      | succ n ih =>
        simp only [pow_succ, Module.End.mul_apply]
        rw [ih, h]
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial]
    simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, hp]

/-- Use the verified geometric splitting: if the normalized projector
is the primitive polynomial kernel and the restricted deck operator
intertwines with the original one, then the primitive minimal polynomial
annihilates the factor. This derives the annihilation, rather than
adding it as an independent field-action assumption. -/
theorem primitive_annihilator_from_projector
    (i : X →ₗ[F] W) (q : W →ₗ[F] X)
    (S : Module.End F X) (T : Module.End F W)
    (hleft : q.comp i = LinearMap.id)
    (hint : ∀ x, i (S x) = T (i x))
    (P : Polynomial F)
    (hproj : (i.comp q).range = (Polynomial.aeval T P).ker) :
    Polynomial.aeval S P = 0 := by
  have hi := (split_projector_range i q hleft).1
  apply LinearMap.ext
  intro x
  change Polynomial.aeval S P x = 0
  apply hi
  rw [polynomial_intertwines i S T hint P x, map_zero]
  have hx : i x ∈ i.range := ⟨x,rfl⟩
  rw [← (split_projector_range i q hleft).2.1, hproj] at hx
  exact hx

/-- A symmetric deck eigenvector with eigenvalue a+a^{-1} is obtained
from the already verified inverse-deck calculation. -/
theorem symmetric_deck_eigenvalue (s : X ≃ₗ[F] X)
    (a : F) (ha : a ≠ 0) (v : X) (hv : s v = a • v) :
    (s.toLinearMap + s.symm.toLinearMap) v = (a+a⁻¹) • v := by
  change s v + s.symm v = _
  rw [hv, PaperIIClean.Manuscript.LabelledGraph.inverse_deck_eigenvalue s a ha v hv, add_smul]

/-- A polynomial vanishing on every eigenvalue in a spanning labelled
decomposition annihilates the entire endomorphism. The actual geometric
cohomology decomposition is the remaining manuscript-specific input. -/
theorem annihilator_of_spanning_eigenvectors
    (T : Module.End F X) (P : Polynomial F)
    (hspan : Submodule.span F {x : X | ∃ a : F, T x = a • x ∧ P.eval a = 0} = ⊤) :
    Polynomial.aeval T P = 0 := by
  have hk : Submodule.span F {x : X | ∃ a : F, T x = a • x ∧ P.eval a = 0} ≤
      (Polynomial.aeval T P).ker := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨a,ha,hP⟩ := hx
    change Polynomial.aeval T P x = 0
    have hpow (n : ℕ) : (T^n) x = a^n • x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Module.End.mul_apply, ha, map_smul, ih, smul_smul]
        rw [mul_comm a, ← pow_succ]
    have he (Q : Polynomial F) : Polynomial.aeval T Q x = Q.eval a • x := by
      change Q.eval₂ (algebraMap F (Module.End F X)) T x = Q.eval a • x
      induction Q using Polynomial.induction_on' with
      | add R S hR hS =>
        rw [Polynomial.eval₂_add, LinearMap.add_apply, hR, hS,
          Polynomial.eval_add, add_smul]
      | monomial n c =>
        rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial]
        simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply, hpow, smul_smul]
    rw [he, hP, zero_smul]
  rw [hspan] at hk
  apply LinearMap.ext
  intro x
  exact hk (show x ∈ (⊤ : Submodule F X) from trivial)

end PolynomialTransfer

section ActualPrimitive
variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {p : ℕ} [Fact (Nat.Prime p)]

/-- Actual geometric point maps give the generator intertwining on the
canonical rational Tate spaces. -/
theorem geometric_deck_intertwines
    (J B : AbelianVarietyData K)
    (i : B.G ⟶ J.G) (TJ : J.G ⟶ J.G) (TB : B.G ⟶ B.G)
    (h : ∀ x : GeometricPoints (M := M) B.G,
      algebraicPointsBetween B J i (algebraicPointsBetween B B TB x) =
      algebraicPointsBetween J J TJ (algebraicPointsBetween B J i x)) :
    letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    ∀ x, canonicalGeometricMap (M := M) (p := p) B J i
      (canonicalGeometricMap (M := M) (p := p) B B TB x) =
      canonicalGeometricMap (M := M) (p := p) J J TJ
        (canonicalGeometricMap (M := M) (p := p) B J i x) := by
  letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  let a := algebraicPointsBetween (M := M) B J i
  let b := algebraicPointsBetween (M := M) B B TB
  let c := algebraicPointsBetween (M := M) J J TJ
  have h' : a.comp b = c.comp a := by
    apply AddMonoidHom.ext
    intro x
    exact h x
  have he : (canonicalRationalMap p a).comp (canonicalRationalMap p b) =
      (canonicalRationalMap p c).comp (canonicalRationalMap p a) := by
    rw [← canonicalRationalMap_comp, ← canonicalRationalMap_comp, h']
  intro x
  exact LinearMap.congr_fun he x

/-- The same actual B, inclusion, projection and symmetric deck
endomorphism are used throughout. The hypothesis hproj is the
geometric identification of the CRT image with the primitive factor;
the cleared splitting is the actual isogeny identity. -/
theorem actual_primitive_annihilator
    (J B : AbelianVarietyData K) (i : B.G ⟶ J.G) (q : J.G ⟶ B.G)
    (TJ : J.G ⟶ J.G) (TB : B.G ⟶ B.G)
    (m : ℕ) (hm : m ≠ 0)
    (hs : ∀ x : GeometricPoints (M := M) B.G,
      algebraicPointsBetween J B q (algebraicPointsBetween B J i x) = m • x)
    (hi : ∀ x : GeometricPoints (M := M) B.G,
      algebraicPointsBetween B J i (algebraicPointsBetween B B TB x) =
      algebraicPointsBetween J J TJ (algebraicPointsBetween B J i x))
    (P : Polynomial ℚ_[p])
    (hproj : letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
             letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
             ((canonicalGeometricMap (M := M) (p := p) B J i).comp
               ((m : ℚ_[p])⁻¹ • canonicalGeometricMap (M := M) (p := p) J B q)).range =
               (Polynomial.aeval (canonicalGeometricMap (M := M) (p := p) J J TJ) P).ker) :
    letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
    Polynomial.aeval (canonicalGeometricMap (M := M) (p := p) B B TB) P = 0 := by
  letI := canonicalTateModule p (GeometricPoints (M := M) J.G)
  letI := canonicalTateModule p (GeometricPoints (M := M) B.G)
  exact primitive_annihilator_from_projector _ _ _ _
    (canonical_normalized_split p
      (algebraicPointsBetween (M := M) B J i)
      (algebraicPointsBetween (M := M) J B q) m hm hs)
    (geometric_deck_intertwines (p := p) J B i TJ TB hi) P hproj

end ActualPrimitive
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.polynomial_intertwines
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.primitive_annihilator_from_projector
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.symmetric_deck_eigenvalue
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.annihilator_of_spanning_eigenvectors
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.geometric_deck_intertwines
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actual_primitive_annihilator

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
noncomputable section
section CRTKernel
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The primitive CRT idempotent has exactly the primitive polynomial
kernel. Only the polynomial Bezout identity and annihilation of the
ambient operator by the product are needed. The geometric identification
of the actual correspondence with this polynomial remains separate. -/
theorem primitive_crt_range_eq_kernel
    (T : Module.End F V) (P Q A B : Polynomial F)
    (hbez : A * P + B * Q = 1)
    (hprod : Polynomial.aeval T (P * Q) = 0) :
    (Polynomial.aeval T (B * Q)).range = (Polynomial.aeval T P).ker := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    change Polynomial.aeval T P (Polynomial.aeval T (B * Q) x) = 0
    have h : Polynomial.aeval T P * Polynomial.aeval T (B * Q) = 0 := by
      rw [← map_mul, show P * (B * Q) = B * (P * Q) by ring, map_mul, hprod, mul_zero]
    exact LinearMap.congr_fun h x
  · intro x hx
    change Polynomial.aeval T P x = 0 at hx
    have hb := congrArg (Polynomial.aeval T) hbez
    rw [map_add, map_one] at hb
    have ha : Polynomial.aeval T (A * P) x = 0 := by
      rw [map_mul, Module.End.mul_apply, hx, map_zero]
    have he := LinearMap.congr_fun hb x
    change Polynomial.aeval T (A * P) x + Polynomial.aeval T (B * Q) x = x at he
    rw [ha, zero_add] at he
    exact ⟨x, he⟩

/-- A normalized splitting agreeing with the CRT polynomial gives the
primitive annihilator without a separate kernel-range premise. -/
theorem primitive_annihilator_from_crt_polynomial
    {X : Type*} [AddCommGroup X] [Module F X]
    (i : X →ₗ[F] V) (q : V →ₗ[F] X)
    (S : Module.End F X) (T : Module.End F V)
    (hleft : q.comp i = LinearMap.id)
    (hint : ∀ x, i (S x) = T (i x))
    (P Q A B : Polynomial F)
    (hbez : A * P + B * Q = 1)
    (hprod : Polynomial.aeval T (P * Q) = 0)
    (hgeom : i.comp q = Polynomial.aeval T (B * Q)) :
    Polynomial.aeval S P = 0 := by
  apply primitive_annihilator_from_projector i q S T hleft hint P
  rw [hgeom]
  exact primitive_crt_range_eq_kernel T P Q A B hbez hprod

end CRTKernel
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.primitive_crt_range_eq_kernel
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.primitive_annihilator_from_crt_polynomial
