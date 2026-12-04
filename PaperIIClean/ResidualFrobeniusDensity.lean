import PaperIIClean.ResidualSemisimpleDescent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RepresentationTheory.Basic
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

/-! Modules 68--69: transport through common coefficient polynomials
and actual rank-two Frobenius matrices. These prove the linear-algebra
parts of lem:promotion and thm:intro-finitefield; they do not construct
automorphic compatible systems or prove the arithmetic comparison. -/
namespace PaperIIClean.Module68
variable {E F F' I G : Type*} [Field E] [Field F] [Field F']
    [Group G] [TopologicalSpace G] [TopologicalSpace F']
    [IsTopologicalRing F'] [T2Space F']

/-- Comparison of one coefficient place extends to every element of the
target Galois group once common coefficient polynomials and density of
the good Frobenius conjugacy classes are established. -/
theorem promoted_charpoly_on_group
    (good : Set I) (P Q : I → Polynomial E) (f : E →+* F) (g : E →+* F')
    (A B : I → Matrix (Fin 2) (Fin 2) F)
    (rho tau : G → (F' × F') →ₗ[F'] (F' × F')) (fr : I → G)
    (ha : ∀ i ∈ good, (A i).charpoly = (P i).map f)
    (hb : ∀ i ∈ good, (B i).charpoly = (Q i).map f)
    (hr : ∀ i ∈ good, (Module19.coordinateMatrix (rho (fr i))).charpoly = (P i).map g)
    (ht : ∀ i ∈ good, (Module19.coordinateMatrix (tau (fr i))).charpoly = (Q i).map g)
    (he : ∀ i ∈ good, (A i).charpoly = (B i).charpoly)
    (hcontR : ∀ x : F' × F', Continuous (fun a : G => rho a x))
    (hcontT : ∀ x : F' × F', Continuous (fun a : G => tau a x))
    (hconjR : ∀ a b : G, (Module19.coordinateMatrix (rho (a*b*a⁻¹))).charpoly =
      (Module19.coordinateMatrix (rho b)).charpoly)
    (hconjT : ∀ a b : G, (Module19.coordinateMatrix (tau (a*b*a⁻¹))).charpoly =
      (Module19.coordinateMatrix (tau b)).charpoly)
    (hD : Dense (Module19.conjugacySaturation (fr '' good))) :
    ∀ a : G, (Module19.coordinateMatrix (rho a)).charpoly =
      (Module19.coordinateMatrix (tau a)).charpoly := by
  have hfrob := Module19.matrix_polynomial_promotion good P Q f g A B
    (fun i => Module19.coordinateMatrix (rho (fr i)))
    (fun i => Module19.coordinateMatrix (tau (fr i))) ha hb hr ht he
  apply Module19.charpoly_eq_on_dense rho tau hcontR hcontT _ hD
  intro a ha'
  obtain ⟨b,⟨i,hi,rfl⟩,c,rfl⟩ := ha'
  rw [hconjR,hconjT,hfrob i hi]

end PaperIIClean.Module68

namespace PaperIIClean.Module69
variable {R : Type*} [CommRing R]

/-- The trace of the square of an actual rank-two matrix. -/
theorem matrix_trace_square (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (A * A) = (Matrix.trace A)^2 - 2 * A.det := by
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.mul_apply,Matrix.det_fin_two]
  ring

/-- Quadratic scalar twisting preserves the determinant of rank two. -/
theorem quadratic_twist_det (A : Matrix (Fin 2) (Fin 2) R) (d : R)
    (hd : d*d = 1) : (d • A).det = A.det := by
  simp only [Matrix.det_fin_two,Matrix.smul_apply,smul_eq_mul]
  calc
    d * A 0 0 * (d * A 1 1) - d * A 0 1 * (d * A 1 0) =
      (d*d) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by ring
    _ = _ := by rw [hd,one_mul]

theorem quadratic_twist_trace (A : Matrix (Fin 2) (Fin 2) R) (d : R) :
    Matrix.trace (d • A) = d * Matrix.trace A := by
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul]
  ring

theorem quadratic_twist_square_trace (A : Matrix (Fin 2) (Fin 2) R) (d : R)
    (hd : d*d = 1) :
    Matrix.trace ((d • A) * (d • A)) = Matrix.trace (A*A) := by
  rw [matrix_trace_square,matrix_trace_square,quadratic_twist_trace,quadratic_twist_det A d hd]
  have h : (d * Matrix.trace A)^2 = (Matrix.trace A)^2 := by
    calc
      (d * Matrix.trace A)^2 = (d*d) * (Matrix.trace A)^2 := by ring
      _ = _ := by rw [hd,one_mul]
  rw [h]

/-- Inert-place formula from the actual Frobenius matrix and its
determinant normalization. -/
theorem inert_trace (A : Matrix (Fin 2) (Fin 2) R) (a norm : R)
    (ha : Matrix.trace A = a) (hd : A.det = norm) :
    Matrix.trace (A*A) = a^2 - 2*norm := by
  rw [matrix_trace_square,ha,hd]

end PaperIIClean.Module69
#print axioms PaperIIClean.Module68.promoted_charpoly_on_group
#print axioms PaperIIClean.Module69.matrix_trace_square
#print axioms PaperIIClean.Module69.quadratic_twist_det
#print axioms PaperIIClean.Module69.quadratic_twist_trace
#print axioms PaperIIClean.Module69.quadratic_twist_square_trace
#print axioms PaperIIClean.Module69.inert_trace

/-! Module 70: the split/inert trace conclusion for an actual
multiplicative rank-two matrix action. The GPRV trace comparison and
Hilbert compatible-system identification are explicit inputs, not
theorems about motives proved here. This is only the trace part of
thm:intro-finitefield. -/
namespace PaperIIClean.Module70
variable {R G I : Type*} [CommRing R] [Monoid G]

/-- The residue-degree-one and residue-degree-two Frobenius
relations give the two different trace formulae. -/
theorem split_inert_trace
    (rho : G →* Matrix (Fin 2) (Fin 2) R)
    (fr fr' : I → G) (degree : I → ℕ)
    (H a norm : I → R) (good : Set I)
    (hdegree : ∀ i ∈ good, degree i = 1 ∨ degree i = 2)
    (hfr : ∀ i ∈ good, fr' i = (fr i)^(degree i))
    (hH : ∀ i ∈ good, H i = Matrix.trace (rho (fr' i)))
    (ha : ∀ i ∈ good, Matrix.trace (rho (fr i)) = a i)
    (hd : ∀ i ∈ good, (rho (fr i)).det = norm i) :
    ∀ i ∈ good, (degree i = 1 → H i = a i) ∧
      (degree i = 2 → H i = (a i)^2 - 2*norm i) := by
  intro i hi
  constructor
  · intro h
    rw [hH i hi,hfr i hi,h,pow_one,ha i hi]
  · intro h
    rw [hH i hi,hfr i hi,h,map_pow,pow_two]
    exact Module69.inert_trace (rho (fr i)) (a i) (norm i) (ha i hi) (hd i hi)

/-- The two possible quadratic descent twists have opposite traces on
the nontrivial coset and equal traces after squaring Frobenius. -/
theorem inert_descent_ambiguity
    (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace ((-1 : R) • A) = -Matrix.trace A ∧
    Matrix.trace (((-1 : R) • A) * ((-1 : R) • A)) = Matrix.trace (A*A) := by
  constructor
  · rw [Module69.quadratic_twist_trace,neg_one_mul]
  · exact Module69.quadratic_twist_square_trace A (-1) (by ring)

end PaperIIClean.Module70
#print axioms PaperIIClean.Module70.split_inert_trace
#print axioms PaperIIClean.Module70.inert_descent_ambiguity

/-! Statement-level proof of the comparison step of lem:promotion
(LaTeX 3065). The two external inputs are Chebotarev density for the
good Frobenius classes and Brauer--Nesbitt for the target semisimple
representations. They appear as explicit hypotheses, not declarations
asserting the missing arithmetic theorems. -/
namespace PaperIIClean.Manuscript.Promotion
variable {E F F' I G : Type*} [Field E] [Field F] [Field F']
    [Group G] [TopologicalSpace G] [TopologicalSpace F']
    [IsTopologicalRing F'] [T2Space F']

theorem promotion_from_external_inputs
    (good : Set I) (P Q : I → Polynomial E) (f : E →+* F) (g : E →+* F')
    (A B : I → Matrix (Fin 2) (Fin 2) F)
    (rho tau : G → (F' × F') →ₗ[F'] (F' × F')) (fr : I → G)
    (ha : ∀ i ∈ good, (A i).charpoly = (P i).map f)
    (hb : ∀ i ∈ good, (B i).charpoly = (Q i).map f)
    (hr : ∀ i ∈ good, (Module19.coordinateMatrix (rho (fr i))).charpoly = (P i).map g)
    (ht : ∀ i ∈ good, (Module19.coordinateMatrix (tau (fr i))).charpoly = (Q i).map g)
    (he : ∀ i ∈ good, (A i).charpoly = (B i).charpoly)
    (hcontR : ∀ x : F' × F', Continuous (fun a : G => rho a x))
    (hcontT : ∀ x : F' × F', Continuous (fun a : G => tau a x))
    (hconjR : ∀ a b : G, (Module19.coordinateMatrix (rho (a*b*a⁻¹))).charpoly =
      (Module19.coordinateMatrix (rho b)).charpoly)
    (hconjT : ∀ a b : G, (Module19.coordinateMatrix (tau (a*b*a⁻¹))).charpoly =
      (Module19.coordinateMatrix (tau b)).charpoly)
    (hChebotarev : Dense (Module19.conjugacySaturation (fr '' good)))
    (hBrauerNesbitt :
      (∀ a : G, (Module19.coordinateMatrix (rho a)).charpoly =
        (Module19.coordinateMatrix (tau a)).charpoly) →
      ∃ e : (F' × F') ≃ₗ[F'] (F' × F'), ∀ a x, rho a (e x) = e (tau a x)) :
    ∃ e : (F' × F') ≃ₗ[F'] (F' × F'), ∀ a x, rho a (e x) = e (tau a x) := by
  apply hBrauerNesbitt
  exact Module68.promoted_charpoly_on_group good P Q f g A B rho tau fr
    ha hb hr ht he hcontR hcontT hconjR hconjT hChebotarev

end PaperIIClean.Manuscript.Promotion
#print axioms PaperIIClean.Manuscript.Promotion.promotion_from_external_inputs

/-! Source-place isomorphism implies the Frobenius polynomial equality
used in lem:promotion, by actual invertible matrix conjugacy. The
arbitrary target place still uses the explicit external comparison. -/
namespace PaperIIClean.Manuscript.Promotion
variable {E F F' I G : Type*} [Field E] [Field F] [Field F']
    [Group G] [TopologicalSpace G] [TopologicalSpace F']
    [IsTopologicalRing F'] [T2Space F']

theorem promotion_from_source_isomorphism
    (good : Set I) (P Q : I → Polynomial E) (f : E →+* F) (g : E →+* F')
    (A B : I → Matrix (Fin 2) (Fin 2) F)
    (rho tau : G → (F' × F') →ₗ[F'] (F' × F')) (fr : I → G)
    (ha : ∀ i ∈ good, (A i).charpoly = (P i).map f)
    (hb : ∀ i ∈ good, (B i).charpoly = (Q i).map f)
    (hr : ∀ i ∈ good, (Module19.coordinateMatrix (rho (fr i))).charpoly = (P i).map g)
    (ht : ∀ i ∈ good, (Module19.coordinateMatrix (tau (fr i))).charpoly = (Q i).map g)
    (U : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (hiso : ∀ i ∈ good, A i = U.val * B i * U.val⁻¹)
    (hcontR : ∀ x : F' × F', Continuous (fun a : G => rho a x))
    (hcontT : ∀ x : F' × F', Continuous (fun a : G => tau a x))
    (hconjR : ∀ a b : G, (Module19.coordinateMatrix (rho (a*b*a⁻¹))).charpoly =
      (Module19.coordinateMatrix (rho b)).charpoly)
    (hconjT : ∀ a b : G, (Module19.coordinateMatrix (tau (a*b*a⁻¹))).charpoly =
      (Module19.coordinateMatrix (tau b)).charpoly)
    (hChebotarev : Dense (Module19.conjugacySaturation (fr '' good)))
    (hBrauerNesbitt :
      (∀ a : G, (Module19.coordinateMatrix (rho a)).charpoly =
        (Module19.coordinateMatrix (tau a)).charpoly) →
      ∃ e : (F' × F') ≃ₗ[F'] (F' × F'), ∀ a x, rho a (e x) = e (tau a x)) :
    ∃ e : (F' × F') ≃ₗ[F'] (F' × F'), ∀ a x, rho a (e x) = e (tau a x) := by
  have he : ∀ i ∈ good, (A i).charpoly = (B i).charpoly := by
    intro i hi
    rw [hiso i hi]
    exact Matrix.charpoly_units_conj U (B i)
  exact promotion_from_external_inputs good P Q f g A B rho tau fr
    ha hb hr ht he hcontR hcontT hconjR hconjT hChebotarev hBrauerNesbitt

end PaperIIClean.Manuscript.Promotion
#print axioms PaperIIClean.Manuscript.Promotion.promotion_from_source_isomorphism

/-! Manuscript lem:promotion with actual Mathlib representations.
The source isomorphism is a single intertwiner of group actions.
The common good set is chosen after omitting the exceptional primes
of both coefficient places. Chebotarev density and the general
semisimple comparison theorem (thm:input-CBN) are explicit inputs.
No arithmetic existence of a Hilbert system is asserted. -/
namespace PaperIIClean.Manuscript.Promotion
noncomputable section
variable {E F F' I G : Type*} [Field E] [Field F] [Field F']
    [Group G] [TopologicalSpace G] [TopologicalSpace F']
    [IsTopologicalRing F'] [T2Space F']

theorem compatible_representations_promotion
    (good : Set I) (P Q : I → Polynomial E)
    (f : E →+* F) (g : E →+* F') (fr : I → G)
    (rho0 tau0 : Representation F G (F × F))
    (rho tau : Representation F' G (F' × F'))
    (e0 : (F × F) ≃ₗ[F] (F × F))
    (hiso : ∀ a x, rho0 a (e0 x) = e0 (tau0 a x))
    (ha : ∀ i ∈ good, (rho0 (fr i)).charpoly = (P i).map f)
    (hb : ∀ i ∈ good, (tau0 (fr i)).charpoly = (Q i).map f)
    (hr : ∀ i ∈ good, (rho (fr i)).charpoly = (P i).map g)
    (ht : ∀ i ∈ good, (tau (fr i)).charpoly = (Q i).map g)
    (hcontR : ∀ x : F' × F', Continuous (fun a : G => rho a x))
    (hcontT : ∀ x : F' × F', Continuous (fun a : G => tau a x))
    (hssR : Module18.InvariantComplements (fun a : G => rho a))
    (hssT : Module18.InvariantComplements (fun a : G => tau a))
    (hChebotarev : Dense (Module19.conjugacySaturation (fr '' good)))
    (hCBN : ∀ (r t : Representation F' G (F' × F')) (D : Set G),
      (∀ x : F' × F', Continuous (fun a : G => r a x)) →
      (∀ x : F' × F', Continuous (fun a : G => t a x)) →
      Module18.InvariantComplements (fun a : G => r a) →
      Module18.InvariantComplements (fun a : G => t a) →
      Dense (Module19.conjugacySaturation D) →
      (∀ a ∈ D, (r a).charpoly = (t a).charpoly) →
      ∃ e : (F' × F') ≃ₗ[F'] (F' × F'), ∀ a x, r a (e x) = e (t a x)) :
    ∃ e : (F' × F') ≃ₗ[F'] (F' × F'), ∀ a x, rho a (e x) = e (tau a x) := by
  have he : ∀ a : G, (rho0 a).charpoly = (tau0 a).charpoly := by
    intro a
    have hconj : rho0 a = e0.conj (tau0 a) := by
      apply LinearMap.ext
      intro x
      change rho0 a x = e0 (tau0 a (e0.symm x))
      simpa only [LinearEquiv.apply_symm_apply] using hiso a (e0.symm x)
    rw [hconj, LinearEquiv.charpoly_conj]
  apply hCBN rho tau (fr '' good) hcontR hcontT hssR hssT hChebotarev
  rintro a ⟨i,hi,rfl⟩
  rw [hr i hi,ht i hi]
  apply Module15.coefficient_polynomial_transport f g
  rw [← ha i hi,← hb i hi]
  exact he (fr i)

end
end PaperIIClean.Manuscript.Promotion
#print axioms PaperIIClean.Manuscript.Promotion.compatible_representations_promotion

/-! prop:direct-residual. Assemble the actual reduced Euler sums
at a family of good Frobenius elements with determinant and density
inputs. The residual action is a genuine semisimple Representation;
the construction from an integral geometric lattice is separate. -/
namespace PaperIIClean.Manuscript.DirectResidual
variable {G k : Type*} [Group G] [Field k] [TopologicalSpace G]
  [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
variable (p a : ℕ) [Fact (Nat.Prime p)] [CharP k p]

theorem residual_decomposition_from_euler
    (rho : Representation k G (k × k)) (delta : G →* k)
    (hcont : ∀ x : k × k, Continuous (fun g : G => rho g x))
    (hvalues : ∀ g, delta g = 1 ∨ delta g = -1)
    (hd : ∀ g, Module18.coordDet (rho g) = delta g)
    (hss : Module18.InvariantComplements (fun g => rho g))
    (s : G) (hs : delta s = -1) (h2 : (2 : k) ≠ 0)
    (S : Set delta.ker) (hD : Dense (Module19.conjugacySaturation S))
    (F : delta.ker → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (t : ∀ i, F i) (A : ∀ i, F i → k)
    (ht : ∀ i ∈ S, t i ≠ 0) (ht1 : ∀ i ∈ S, t i ≠ 1)
    (hzero : ∀ i ∈ S, A i 0 = 0)
    (hpow : ∀ i ∈ S, ∀ y : F i, y ≠ 0 → A i y ^ (p^a) = 1)
    (hcard : ∀ i ∈ S, p ∣ Fintype.card (F i)-1)
    (htrace : ∀ i ∈ S, Module18.coordTrace (rho (i : G)) =
      Module7.reducedEulerSum (A i) (t i)) :
    ∃ e : (k × k) ≃ₗ[k] (k × k), ∀ (g : G) (x : k × k),
      rho g (e x) = e (x.1,delta g*x.2) := by
  have hone : ∀ x : k × k, rho 1 x = x := by
    intro x
    rw [map_one]
    rfl
  have hmul : ∀ g h : G, ∀ x : k × k, rho (g*h) x = rho g (rho h x) := by
    intro g h x
    rw [map_mul]
    rfl
  apply Module19.residual_equivalence_from_dense_frobenius
    (fun g => rho g) delta hone hmul hcont hvalues hd hss s hs h2 S hD
  intro i hi
  apply (Module19.coordinate_unipotent_iff _).mpr
  constructor
  · rw [htrace i hi]
    exact Module7.reducedEulerSum_eq_two (p := p) (A i) (t i) a
      (ht i hi) (ht1 i hi) (hzero i hi) (hpow i hi) (hcard i hi)
  · rw [hd]
    exact i.property

end PaperIIClean.Manuscript.DirectResidual
#print axioms PaperIIClean.Manuscript.DirectResidual.residual_decomposition_from_euler

/-! thm:intro-finitefield, trace part. Identify the eigenvalue sum
and product from an actual factorization of the Frobenius polynomial,
and compare all three expressions in the split and inert cases.
Automorphy and the arithmetic trace comparison remain explicit inputs. -/
namespace PaperIIClean.Manuscript.IntroFiniteField
variable {E G : Type*} [Field E] [Monoid G]

theorem split_inert_eigenvalue_formula
    (rho : G →* Matrix (Fin 2) (Fin 2) E)
    (fr fr' : G) (f : ℕ) (hf : f = 1 ∨ f = 2)
    (hfr : fr' = fr^f) (H a n alpha beta : E)
    (hH : H = Matrix.trace (rho fr'))
    (hpoly : (rho fr).charpoly =
      (Polynomial.X : Polynomial E)^2-Polynomial.C a*Polynomial.X+Polynomial.C n)
    (hfactor : (Polynomial.X : Polynomial E)^2-Polynomial.C a*Polynomial.X+Polynomial.C n =
      (Polynomial.X-Polynomial.C alpha)*(Polynomial.X-Polynomial.C beta)) :
    H = alpha^f+beta^f ∧
      (f = 1 → H = a) ∧ (f = 2 → H = a^2-2*n) := by
  have hAB : (Polynomial.X-Polynomial.C alpha)*(Polynomial.X-Polynomial.C beta) =
      (Polynomial.X : Polynomial E)^2-Polynomial.C (alpha+beta)*Polynomial.X+
      Polynomial.C (alpha*beta) := by
    rw [map_add,map_mul]
    ring
  obtain ⟨ha,hn⟩ := (Module19.quadratic_coefficients_iff a n (alpha+beta) (alpha*beta)).mp
    (hfactor.trans hAB)
  have hM : (rho fr).charpoly =
      (Polynomial.X : Polynomial E)^2-Polynomial.C (Matrix.trace (rho fr))*Polynomial.X+
      Polynomial.C (rho fr).det := by
    rw [Module19.matrix_charpoly_two]
    simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.det_fin_two]
  obtain ⟨htr,hdet⟩ :=
    (Module19.quadratic_coefficients_iff (Matrix.trace (rho fr)) (rho fr).det a n).mp
      (hM.symm.trans hpoly)
  have hs : f = 1 → H = a := by
    intro h
    rw [hH,hfr,h,pow_one,htr]
  have hi : f = 2 → H = a^2-2*n := by
    intro h
    rw [hH,hfr,h,map_pow,pow_two]
    exact Module69.inert_trace (rho fr) a n htr hdet
  refine ⟨?_,hs,hi⟩
  rcases hf with h | h
  · rw [h,pow_one,pow_one,← ha]
    exact hs h
  · rw [h,hi h,ha,hn]
    ring

end PaperIIClean.Manuscript.IntroFiniteField
#print axioms PaperIIClean.Manuscript.IntroFiniteField.split_inert_eigenvalue_formula

/-! thm:intro-residual: a quadratic twist of a split trivial/sign
residual representation is explicitly isomorphic to the original
ordered direct sum by swapping the two character coordinates.
The comparison of actual descents with such twists remains external. -/
namespace PaperIIClean.Manuscript.IntroResidual
variable {k G : Type*} [Field k] [Group G]

theorem quadratic_twist_residual_equivalence
    (rho tau : Representation k G (k × k))
    (delta : G →* k) (hdelta : ∀ g, delta g = 1 ∨ delta g = -1)
    (e : (k × k) ≃ₗ[k] (k × k))
    (he : ∀ g x, rho g (e x) = e (x.1,delta g*x.2))
    (ht : ∀ g x, tau g x = delta g • rho g x) :
    ∃ e' : (k × k) ≃ₗ[k] (k × k),
      ∀ g x, tau g (e' x) = e' (x.1,delta g*x.2) := by
  let swap : (k × k) ≃ₗ[k] (k × k) :=
    { toFun := fun x => (x.2,x.1)
      invFun := fun x => (x.2,x.1)
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by cases x; rfl
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  refine ⟨swap.trans e,?_⟩
  intro g x
  change tau g (e (x.2,x.1)) = e (delta g*x.2,x.1)
  rw [ht,he,← e.map_smul]
  have hpair : (delta g*x.2,delta g*(delta g*x.1)) = (delta g*x.2,x.1) := by
    rw [← mul_assoc,Module15.sign_character_square delta hdelta g,one_mul]
  exact congrArg (fun y : k × k => e y) hpair

end PaperIIClean.Manuscript.IntroResidual
#print axioms PaperIIClean.Manuscript.IntroResidual.quadratic_twist_residual_equivalence

 
/-! Batch B: the weight obstruction in lem:B-irreducible. The cited
rank-one classification and geometric purity give incompatible orders. -/
namespace PaperIIClean.Manuscript.PurityObstruction

theorem integral_power_not_weight_one (q : ℝ) (hq : 1 < q) (n : ℤ) :
    (q ^ n)^2 ≠ q := by
  intro h
  have hq0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq)
  have hh : q ^ (n+n) = q ^ (1 : ℤ) := by
    rw [zpow_add₀ hq0, zpow_one, ← pow_two]
    exact h
  have hn := (zpow_right_strictMono₀ hq).injective hh
  omega

theorem finite_factor_purity_contradiction (q r : ℝ) (hq : 1 < q)
    (n : ℤ) (hr : r = q ^ (-n)) (hpure : r^2 = q) : False := by
  apply integral_power_not_weight_one q hq (-n)
  rw [← hr]
  exact hpure

/-- The two cited comparison results, once applicable to an invariant
line, rule out any nonzero simultaneous eigenvector. -/
theorem no_invariant_eigenline {G E V : Type*} [Group G] [Field E]
    [AddCommGroup V] [Module E V]
    (rho : Representation E G V) (fr : G) (q : ℝ) (hq : 1 < q)
    (absVal : E → ℝ)
    (hpurity : ∀ v : V, v ≠ 0 → ∀ t : E,
      rho fr v = t • v → (absVal t)^2 = q)
    (hclassification : ∀ (v : V) (chi : G →* E), v ≠ 0 →
      (∀ g, rho g v = chi g • v) →
      ∃ n : ℤ, absVal (chi fr) = q ^ (-n)) :
    ¬ ∃ (v : V) (chi : G →* E), v ≠ 0 ∧ ∀ g, rho g v = chi g • v := by
  rintro ⟨v,chi,hv,he⟩
  obtain ⟨n,hn⟩ := hclassification v chi hv he
  exact finite_factor_purity_contradiction q (absVal (chi fr)) hq n hn
    (hpurity v hv (chi fr) (he fr))

end PaperIIClean.Manuscript.PurityObstruction
#print axioms PaperIIClean.Manuscript.PurityObstruction.integral_power_not_weight_one
#print axioms PaperIIClean.Manuscript.PurityObstruction.no_invariant_eigenline


/-! Complete the linear irreducibility deduction in lem:B-irreducible:
a proper nonzero invariant submodule of a two-dimensional representation
is a line, and its character is constructed from the action itself. -/
namespace PaperIIClean.Manuscript.PurityObstruction
noncomputable section
variable {G E V : Type*} [Group G] [Field E] [AddCommGroup V] [Module E V]
variable [FiniteDimensional E V]

theorem invariant_line_character (rho : Representation E G V)
    (S : Submodule E V) (hS : Module.finrank E S = 1)
    (hs : ∀ g v, v ∈ S → rho g v ∈ S) :
    ∃ (v : V) (chi : G →* E), v ≠ 0 ∧ v ∈ S ∧
      ∀ g, rho g v = chi g • v := by
  classical
  obtain ⟨e⟩ := (Module.nonempty_linearEquiv_iff_finrank_eq_one).mpr hS
  let v : S := e (1 : E)
  have hv : v ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : E) ≠ 0)
    apply e.injective
    simpa only [map_zero] using h
  let A (g : G) : S →ₗ[E] S :=
    { toFun := fun t => ⟨rho g t.val,hs g t.val t.property⟩
      map_add' := fun a b => Subtype.ext (map_add (rho g) a.val b.val)
      map_smul' := fun c a => Subtype.ext (map_smul (rho g) c a.val) }
  let c (g : G) : E := e.symm (A g v)
  have hc (g : G) : rho g v.val = c g • v.val := by
    have he : A g v = e (c g) := (e.apply_symm_apply (A g v)).symm
    have hm : e (c g) = c g • v := by
      change e (c g) = c g • e 1
      rw [← map_smul,smul_eq_mul,mul_one]
    exact congrArg Subtype.val (he.trans hm)
  have hn : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  have cancel (a b : E) (h : a • v.val = b • v.val) : a = b := by
    have hz : (a-b) • v.val = 0 := by rw [sub_smul,h,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)
  let chi : G →* E :=
    { toFun := c
      map_one' := by
        apply cancel
        rw [← hc, map_one]
        simp
      map_mul' := fun g h => by
        apply cancel
        rw [← hc, map_mul]
        change rho g (rho h v.val) = (c g*c h) • v.val
        rw [hc h,map_smul,hc g,smul_smul,mul_comm (c h) (c g)] }
  exact ⟨v.val,chi,hn,v.property,hc⟩

/-- The original weight argument rules out every proper nonzero
invariant submodule, not only previously supplied eigencharacters. -/
theorem rank_two_irreducible_from_purity
    (rho : Representation E G V) (hV : Module.finrank E V = 2)
    (fr : G) (q : ℝ) (hq : 1 < q) (absVal : E → ℝ)
    (hpurity : ∀ v : V, v ≠ 0 → ∀ t : E,
      rho fr v = t • v → (absVal t)^2 = q)
    (hclassification : ∀ (v : V) (chi : G →* E), v ≠ 0 →
      (∀ g, rho g v = chi g • v) →
      ∃ n : ℤ, absVal (chi fr) = q ^ (-n)) :
    ∀ S : Submodule E V, (∀ g v, v ∈ S → rho g v ∈ S) →
      S = ⊥ ∨ S = ⊤ := by
  intro S hs
  by_cases hb : S = ⊥
  · exact Or.inl hb
  right
  by_contra ht
  have hlt := Submodule.finrank_lt ht
  rw [hV] at hlt
  have hn : Module.finrank E S ≠ 0 := fun he => hb (Submodule.finrank_eq_zero.mp he)
  have h1 : Module.finrank E S = 1 := by omega
  obtain ⟨v,chi,hv,_,he⟩ := invariant_line_character rho S h1 hs
  exact (no_invariant_eigenline rho fr q hq absVal hpurity hclassification) ⟨v,chi,hv,he⟩

end
end PaperIIClean.Manuscript.PurityObstruction
#print axioms PaperIIClean.Manuscript.PurityObstruction.invariant_line_character
#print axioms PaperIIClean.Manuscript.PurityObstruction.rank_two_irreducible_from_purity


/-! Manuscript lem:promotion: allow the comparison set of good primes
to depend on the target coefficient place, as required when omitting
the exceptional primes and both coefficient characteristics. This uses
the existing representation-level promotion theorem at each place. -/
namespace PaperIIClean.Manuscript.Promotion
noncomputable section
variable {I J G E F : Type*} [Group G] [TopologicalSpace G]
  [Field E] [Field F]
variable (K : J → Type*) [∀ j, Field (K j)] [∀ j, TopologicalSpace (K j)]
  [∀ j, IsTopologicalRing (K j)] [∀ j, T2Space (K j)]

theorem promotion_all_coefficient_places
    (good : J → Set I) (P Q : I → Polynomial E)
    (f : E →+* F) (g : ∀ j, E →+* K j) (fr : I → G)
    (rho0 tau0 : Representation F G (F × F))
    (rho tau : ∀ j, Representation (K j) G (K j × K j))
    (e0 : (F × F) ≃ₗ[F] (F × F))
    (hiso : ∀ a x, rho0 a (e0 x) = e0 (tau0 a x))
    (ha : ∀ j i, i ∈ good j → (rho0 (fr i)).charpoly = (P i).map f)
    (hb : ∀ j i, i ∈ good j → (tau0 (fr i)).charpoly = (Q i).map f)
    (hr : ∀ j i, i ∈ good j → (rho j (fr i)).charpoly = (P i).map (g j))
    (ht : ∀ j i, i ∈ good j → (tau j (fr i)).charpoly = (Q i).map (g j))
    (hcontR : ∀ j (x : K j × K j), Continuous (fun a : G => rho j a x))
    (hcontT : ∀ j (x : K j × K j), Continuous (fun a : G => tau j a x))
    (hssR : ∀ j, Module18.InvariantComplements (fun a : G => rho j a))
    (hssT : ∀ j, Module18.InvariantComplements (fun a : G => tau j a))
    (hChebotarev : ∀ j, Dense (Module19.conjugacySaturation (fr '' good j)))
    (hCBN : ∀ j (r t : Representation (K j) G (K j × K j)) (D : Set G),
      (∀ x : K j × K j, Continuous (fun a : G => r a x)) →
      (∀ x : K j × K j, Continuous (fun a : G => t a x)) →
      Module18.InvariantComplements (fun a : G => r a) →
      Module18.InvariantComplements (fun a : G => t a) →
      Dense (Module19.conjugacySaturation D) →
      (∀ a ∈ D, (r a).charpoly = (t a).charpoly) →
      ∃ e : (K j × K j) ≃ₗ[K j] (K j × K j), ∀ a x, r a (e x) = e (t a x)) :
    ∀ j, ∃ e : (K j × K j) ≃ₗ[K j] (K j × K j),
      ∀ a x, rho j a (e x) = e (tau j a x) := by
  intro j
  exact compatible_representations_promotion (good j) P Q f (g j) fr
    rho0 tau0 (rho j) (tau j) e0 hiso (ha j) (hb j) (hr j) (ht j)
    (hcontR j) (hcontT j) (hssR j) (hssT j) (hChebotarev j) (hCBN j)

end
end PaperIIClean.Manuscript.Promotion
#print axioms PaperIIClean.Manuscript.Promotion.promotion_all_coefficient_places
