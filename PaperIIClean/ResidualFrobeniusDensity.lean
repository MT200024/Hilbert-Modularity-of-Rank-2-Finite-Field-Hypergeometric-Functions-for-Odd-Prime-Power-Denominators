import PaperIIClean.ResidualSemisimpleDescent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic

/-!
Paper II (2026-11-24): prop:direct-residual, thm:intro-residual,
thm:input-CBN, lem:promotion. This module formalizes the continuity and
conjugacy-class passage and uses actual matrix characteristic polynomials.
The arithmetic density of the Frobenius conjugacy classes is an explicit
hypothesis, not a proved Chebotarev theorem. Geometric realization and
construction of the residual semisimplification remain outside this file.
-/

namespace PaperIIClean.Module19

section MatrixPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]

/-- The characteristic polynomial of a two by two matrix. -/
theorem matrix_charpoly_two (A : Matrix (Fin 2) (Fin 2) R) :
    A.charpoly = (Polynomial.X : Polynomial R)^2 -
      Polynomial.C (A 0 0 + A 1 1)*Polynomial.X +
      Polynomial.C (A 0 0*A 1 1 - A 0 1*A 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ h01, Matrix.charmatrix_apply_ne _ _ _ h10]
  simp only [map_add, map_sub, map_mul]
  ring

/-- Characteristic polynomials commute with entrywise reduction. -/
theorem matrix_charpoly_reduction (f : R →+* S) (A : Matrix (Fin 2) (Fin 2) R) :
    (A.map f).charpoly = A.charpoly.map f :=
  Matrix.charpoly_map A f

/-- Trace and determinant coefficients determine one another and the full
quadratic polynomial, without a characteristic-zero hypothesis. -/
theorem quadratic_coefficients_iff (t d u e : R) :
    ((Polynomial.X : Polynomial R)^2 - Polynomial.C t*Polynomial.X + Polynomial.C d =
      Polynomial.X^2 - Polynomial.C u*Polynomial.X + Polynomial.C e) ↔
      t = u ∧ d = e := by
  constructor
  · intro h
    have ht := congrArg (fun P : Polynomial R => P.coeff 1) h
    have hd := congrArg (fun P : Polynomial R => P.coeff 0) h
    have ht' : -t = -u := by simpa using ht
    have hd' : d = e := by simpa using hd
    exact ⟨neg_inj.mp ht', hd'⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end MatrixPolynomial

section Coordinates
variable {k : Type*} [Field k]

/-- The matrix of the linear operator in the two standard coordinate vectors. -/
def coordinateMatrix (A : (k × k) →ₗ[k] (k × k)) : Matrix (Fin 2) (Fin 2) k :=
  !![(A (1,0)).1, (A (0,1)).1; (A (1,0)).2, (A (0,1)).2]

/-- Identification of Module 18's coordinate invariants with an actual
Mathlib characteristic polynomial. -/
theorem coordinate_charpoly (A : (k × k) →ₗ[k] (k × k)) :
    (coordinateMatrix A).charpoly = (Polynomial.X : Polynomial k)^2 -
      Polynomial.C (Module18.coordTrace A)*Polynomial.X + Polynomial.C (Module18.coordDet A) := by
  rw [matrix_charpoly_two]
  simp [coordinateMatrix, Module18.coordTrace, Module18.coordDet, Module8.columnDet, mul_comm]

/-- Equality of characteristic polynomials is precisely equality of both
coordinate invariants. -/
theorem coordinate_charpoly_eq_iff (A B : (k × k) →ₗ[k] (k × k)) :
    (coordinateMatrix A).charpoly = (coordinateMatrix B).charpoly ↔
      Module18.coordTrace A = Module18.coordTrace B ∧ Module18.coordDet A = Module18.coordDet B := by
  rw [coordinate_charpoly, coordinate_charpoly]
  exact quadratic_coefficients_iff _ _ _ _

/-- The residual polynomial condition is equivalent to trace two and determinant one. -/
theorem coordinate_unipotent_iff (A : (k × k) →ₗ[k] (k × k)) :
    (coordinateMatrix A).charpoly = (Polynomial.X - 1)^2 ↔
      Module18.coordTrace A = 2 ∧ Module18.coordDet A = 1 := by
  have h := Module8.residual_polynomial (2 : k) 1 rfl rfl
  rw [coordinate_charpoly, ← h]
  exact quadratic_coefficients_iff _ _ _ _

/-- Cyclicity of trace for two coordinate operators. -/
theorem coordinate_trace_cyclic (A B : (k × k) →ₗ[k] (k × k)) :
    Module18.coordTrace (A.comp B) = Module18.coordTrace (B.comp A) := by
  rw [Module18.coordTrace_comp, Module18.coordTrace_comp]
  ring

end Coordinates

section Conjugation
variable {G k : Type*} [Group G] [Field k]

/-- Union of conjugacy classes represented by elements of S. -/
def conjugacySaturation (S : Set G) : Set G :=
  {g | ∃ s ∈ S, ∃ a : G, g = a*s*a⁻¹}

/-- Trace is a class function for an actual multiplicative linear action. -/
theorem trace_conjugate (rho : G → (k × k) →ₗ[k] (k × k))
    (hmul : ∀ g h x, rho (g*h) x = rho g (rho h x)) (a s : G) :
    Module18.coordTrace (rho (a*s*a⁻¹)) = Module18.coordTrace (rho s) := by
  have hcomp : rho (a*s*a⁻¹) = (rho (a*s)).comp (rho a⁻¹) := by
    apply LinearMap.ext
    intro x
    exact hmul (a*s) a⁻¹ x
  have hcomp' : (rho a⁻¹).comp (rho (a*s)) = rho s := by
    have he : a⁻¹*(a*s) = s := by simp [← mul_assoc]
    apply LinearMap.ext
    intro x
    change rho a⁻¹ (rho (a*s) x) = rho s x
    rw [← hmul, he]
  rw [hcomp, coordinate_trace_cyclic, hcomp']

/-- A trace identity on representatives extends to their conjugacy classes. -/
theorem trace_on_saturation (rho : G → (k × k) →ₗ[k] (k × k))
    (hmul : ∀ g h x, rho (g*h) x = rho g (rho h x))
    (S : Set G) (t : k) (ht : ∀ s ∈ S, Module18.coordTrace (rho s) = t) :
    ∀ g ∈ conjugacySaturation S, Module18.coordTrace (rho g) = t := by
  intro g hg
  obtain ⟨s,hs,a,rfl⟩ := hg
  rw [trace_conjugate rho hmul]
  exact ht s hs

end Conjugation

section Density
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Two continuous functions agreeing on a dense subset agree everywhere. -/
theorem continuous_eq_on_dense (D : Set X) (hD : Dense D) (f g : X → Y)
    (hf : Continuous f) (hg : Continuous g) (he : ∀ x ∈ D, f x = g x) :
    ∀ x, f x = g x := by
  intro x
  have hc : IsClosed {z : X | f z = g z} := isClosed_eq hf hg
  have hsub : D ⊆ {z : X | f z = g z} := he
  exact (closure_minimal hsub hc) (hD x)

end Density

section ContinuousCoordinates
variable {X k : Type*} [TopologicalSpace X] [Field k]
variable [TopologicalSpace k] [IsTopologicalRing k]

/-- Continuous matrix columns give continuous trace. -/
theorem continuous_coordTrace (rho : X → (k × k) →ₗ[k] (k × k))
    (h : ∀ x : k × k, Continuous (fun g : X => rho g x)) :
    Continuous (fun g : X => Module18.coordTrace (rho g)) := by
  exact (h (1,0)).fst.add (h (0,1)).snd

/-- Continuous matrix columns give continuous determinant. -/
theorem continuous_coordDet (rho : X → (k × k) →ₗ[k] (k × k))
    (h : ∀ x : k × k, Continuous (fun g : X => rho g x)) :
    Continuous (fun g : X => Module18.coordDet (rho g)) := by
  exact ((h (1,0)).fst.mul (h (0,1)).snd).sub ((h (1,0)).snd.mul (h (0,1)).fst)

variable [T2Space k]

/-- Equality of characteristic polynomials on a dense set extends to all
points by continuity of the two coefficients. -/
theorem charpoly_eq_on_dense (rho tau : X → (k × k) →ₗ[k] (k × k))
    (hr : ∀ x : k × k, Continuous (fun g : X => rho g x))
    (ht : ∀ x : k × k, Continuous (fun g : X => tau g x))
    (D : Set X) (hD : Dense D)
    (he : ∀ g ∈ D, (coordinateMatrix (rho g)).charpoly = (coordinateMatrix (tau g)).charpoly) :
    ∀ g, (coordinateMatrix (rho g)).charpoly = (coordinateMatrix (tau g)).charpoly := by
  have htr := continuous_eq_on_dense D hD _ _ (continuous_coordTrace rho hr)
    (continuous_coordTrace tau ht) (fun g hg => ((coordinate_charpoly_eq_iff _ _).mp (he g hg)).1)
  have hdet := continuous_eq_on_dense D hD _ _ (continuous_coordDet rho hr)
    (continuous_coordDet tau ht) (fun g hg => ((coordinate_charpoly_eq_iff _ _).mp (he g hg)).2)
  intro g
  exact (coordinate_charpoly_eq_iff _ _).mpr ⟨htr g,hdet g⟩

end ContinuousCoordinates

section ResidualDensity
variable {G k : Type*} [Group G] [TopologicalSpace G] [Field k]
variable [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]

/-- The density argument on the actual kernel subgroup. The set S consists
of representatives of Frobenius classes in that subgroup. -/
theorem trace_on_dense_kernel (rho : G → (k × k) →ₗ[k] (k × k))
    (delta : G →* k) (hmul : ∀ g h x, rho (g*h) x = rho g (rho h x))
    (hcont : ∀ x : k × k, Continuous (fun g : G => rho g x))
    (S : Set delta.ker) (hD : Dense (conjugacySaturation S))
    (hF : ∀ s ∈ S, (coordinateMatrix (rho (s : G))).charpoly = (Polynomial.X - 1)^2) :
    ∀ g : G, delta g = 1 → Module18.coordTrace (rho g) = 2 := by
  let r : delta.ker → (k × k) →ₗ[k] (k × k) := fun s => rho (s : G)
  have hr : ∀ g h x, r (g*h) x = r g (r h x) := by
    intro g h x
    exact hmul (g : G) (h : G) x
  have htr : ∀ s ∈ S, Module18.coordTrace (r s) = 2 := by
    intro s hs
    exact ((coordinate_unipotent_iff _).mp (hF s hs)).1
  have hsat := trace_on_saturation r hr S 2 htr
  have hc : Continuous (fun s : delta.ker => Module18.coordTrace (r s)) :=
    (continuous_coordTrace rho hcont).comp continuous_subtype_val
  have ha := continuous_eq_on_dense (conjugacySaturation S) hD _ (fun _ => (2 : k))
    hc continuous_const hsat
  intro g hg
  exact ha ⟨g,hg⟩

/-- Residual decomposition from characteristic polynomials on a dense union
of conjugacy classes, with global determinant equal to the sign character.
The construction of S and proof of its density are arithmetic inputs. -/
theorem residual_equivalence_from_dense_frobenius
    (rho : G → (k × k) →ₗ[k] (k × k)) (delta : G →* k)
    (hone : ∀ x, rho 1 x = x)
    (hmul : ∀ g h x, rho (g*h) x = rho g (rho h x))
    (hcont : ∀ x : k × k, Continuous (fun g : G => rho g x))
    (hvalues : ∀ g, delta g = 1 ∨ delta g = -1)
    (hd : ∀ g, Module18.coordDet (rho g) = delta g)
    (hss : Module18.InvariantComplements rho) (s : G) (hs : delta s = -1)
    (h2 : (2 : k) ≠ 0) (S : Set delta.ker)
    (hD : Dense (conjugacySaturation S))
    (hF : ∀ t ∈ S, (coordinateMatrix (rho (t : G))).charpoly = (Polynomial.X - 1)^2) :
    ∃ e : (k × k) ≃ₗ[k] (k × k), ∀ (g : G) (x : k × k),
      rho g (e x) = e (x.1,delta g*x.2) := by
  exact Module18.semisimple_sign_equivalence rho delta hone hmul hvalues
    (trace_on_dense_kernel rho delta hmul hcont S hD hF) hd hss s hs h2

end ResidualDensity

section Promotion
variable {E F F' : Type*} [Field E] [Field F] [Field F']
variable {I : Type*}

/-- Compatibility transport for actual matrix characteristic polynomials,
with the common coefficient polynomials explicitly identified. -/
theorem matrix_polynomial_promotion (good : Set I) (P Q : I → Polynomial E)
    (f : E →+* F) (g : E →+* F')
    (A B : I → Matrix (Fin 2) (Fin 2) F)
    (A' B' : I → Matrix (Fin 2) (Fin 2) F')
    (ha : ∀ i ∈ good, (A i).charpoly = (P i).map f)
    (hb : ∀ i ∈ good, (B i).charpoly = (Q i).map f)
    (ha' : ∀ i ∈ good, (A' i).charpoly = (P i).map g)
    (hb' : ∀ i ∈ good, (B' i).charpoly = (Q i).map g)
    (he : ∀ i ∈ good, (A i).charpoly = (B i).charpoly) :
    ∀ i ∈ good, (A' i).charpoly = (B' i).charpoly := by
  intro i hi
  rw [ha' i hi, hb' i hi]
  apply Module15.coefficient_polynomial_transport f g
  rw [← ha i hi, ← hb i hi]
  exact he i hi

end Promotion

end PaperIIClean.Module19

#print axioms PaperIIClean.Module19.matrix_charpoly_two
#print axioms PaperIIClean.Module19.matrix_charpoly_reduction
#print axioms PaperIIClean.Module19.quadratic_coefficients_iff
#print axioms PaperIIClean.Module19.coordinateMatrix
#print axioms PaperIIClean.Module19.coordinate_charpoly
#print axioms PaperIIClean.Module19.coordinate_charpoly_eq_iff
#print axioms PaperIIClean.Module19.coordinate_unipotent_iff
#print axioms PaperIIClean.Module19.coordinate_trace_cyclic
#print axioms PaperIIClean.Module19.conjugacySaturation
#print axioms PaperIIClean.Module19.trace_conjugate
#print axioms PaperIIClean.Module19.trace_on_saturation
#print axioms PaperIIClean.Module19.continuous_eq_on_dense
#print axioms PaperIIClean.Module19.continuous_coordTrace
#print axioms PaperIIClean.Module19.continuous_coordDet
#print axioms PaperIIClean.Module19.charpoly_eq_on_dense
#print axioms PaperIIClean.Module19.trace_on_dense_kernel
#print axioms PaperIIClean.Module19.residual_equivalence_from_dense_frobenius
#print axioms PaperIIClean.Module19.matrix_polynomial_promotion
