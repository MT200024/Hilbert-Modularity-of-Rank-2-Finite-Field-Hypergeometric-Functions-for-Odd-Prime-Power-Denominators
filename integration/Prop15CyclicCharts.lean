import Prop15CyclicTransfer

/-! The actual cyclic pullback restricts to both Euler chart rings
and their localizations. This supplies the maps of affine spectra
needed for the geometric quotient; it does not assume geometric
transfer or identify the primitive factor. -/
namespace PaperIIExternal.NormalizedEuler
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (n p : ℕ)
local notation "F" => EulerField K xi n
local notation "E" => EulerField K xi (n*p)
variable [Fact (Irreducible (kummerPolynomial K xi n))]
  [Fact (Irreducible (kummerPolynomial K xi (n*p)))]

theorem oldPull_hyperellipticV :
    oldPull K xi n p (eulerHyperellipticV K xi n) =
      eulerHyperellipticV K xi (n*p) := by
  have hp : (uCoordinate K xi (n*p)^p)^n =
      uCoordinate K xi (n*p)^(n*p) := by
    rw [← pow_mul, Nat.mul_comm p n]
  unfold eulerHyperellipticV
  simp only [map_sub, map_mul, map_add, map_one, map_ofNat, AlgHom.commutes,
    oldPull_x, map_pow, oldPull_u, hp]

theorem oldPull_chartU (b : Bool) :
    oldPull K xi n p (eulerChartU K xi n b) =
      eulerChartU K xi (n*p) b ^ p := by
  cases b
  · exact oldPull_u K xi n p
  · simp only [eulerChartU, if_true, map_inv₀, oldPull_u, inv_pow]

theorem oldPull_chartV (b : Bool) :
    oldPull K xi n p (eulerChartV K xi n b) =
      eulerChartV K xi (n*p) b := by
  have hp : (uCoordinate K xi (n*p)^p)^n =
      uCoordinate K xi (n*p)^(n*p) := by
    rw [← pow_mul, Nat.mul_comm p n]
  cases b
  · exact oldPull_hyperellipticV K xi n p
  · simp only [eulerChartV, if_true, map_div₀, oldPull_hyperellipticV,
      map_pow, oldPull_u, hp]

theorem oldPull_chart_mem (b : Bool) (y : F)
    (hy : y ∈ eulerChart K xi n b) :
    oldPull K xi n p y ∈ eulerChart K xi (n*p) b := by
  let A := eulerChart K xi (n*p) b
  have hU : eulerChartU K xi (n*p) b ∈ A := Algebra.subset_adjoin (by simp)
  have hV : eulerChartV K xi (n*p) b ∈ A := Algebra.subset_adjoin (by simp)
  have le : eulerChart K xi n b ≤ A.comap (oldPull K xi n p) := by
    change Algebra.adjoin K _ ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change t ∈ ({eulerChartU K xi n b, eulerChartV K xi n b} : Set F) at ht
    change oldPull K xi n p t ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rw [oldPull_chartU]
      exact A.pow_mem hU p
    · rw [oldPull_chartV]
      exact hV
  exact le hy

/-- The actual morphism of chart coordinate algebras, not an
abstract map supplied as a hypothesis. -/
def oldPullChartHom (b : Bool) :
    eulerChart K xi n b →ₐ[K] eulerChart K xi (n*p) b where
  toFun y := ⟨oldPull K xi n p y, oldPull_chart_mem K xi n p b y y.property⟩
  map_one' := Subtype.ext (map_one (oldPull K xi n p))
  map_mul' a b := Subtype.ext (map_mul (oldPull K xi n p) (a : F) (b : F))
  map_zero' := Subtype.ext (map_zero (oldPull K xi n p))
  map_add' a b := Subtype.ext (map_add (oldPull K xi n p) (a : F) (b : F))
  commutes' c := Subtype.ext ((oldPull K xi n p).commutes c)

theorem oldPull_overlap_mem (b : Bool) (y : F)
    (hy : y ∈ eulerChartOverlap K xi n b) :
    oldPull K xi n p y ∈ eulerChartOverlap K xi (n*p) b := by
  let A := eulerChartOverlap K xi (n*p) b
  have hU : eulerChartU K xi (n*p) b ∈ A := Algebra.subset_adjoin (by simp)
  have hI : (eulerChartU K xi (n*p) b)⁻¹ ∈ A :=
    Algebra.subset_adjoin (by simp)
  have hV : eulerChartV K xi (n*p) b ∈ A := Algebra.subset_adjoin (by simp)
  have le : eulerChartOverlap K xi n b ≤ A.comap (oldPull K xi n p) := by
    change Algebra.adjoin K _ ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change t ∈ insert (eulerChartU K xi n b)
      (insert (eulerChartU K xi n b)⁻¹ ({eulerChartV K xi n b} : Set F)) at ht
    change oldPull K xi n p t ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · rw [oldPull_chartU]
      exact A.pow_mem hU p
    · rw [map_inv₀, oldPull_chartU, ← inv_pow]
      exact A.pow_mem hI p
    · rw [oldPull_chartV]
      exact hV
  exact le hy

def oldPullOverlapHom (b : Bool) :
    eulerChartOverlap K xi n b →ₐ[K] eulerChartOverlap K xi (n*p) b where
  toFun y := ⟨oldPull K xi n p y, oldPull_overlap_mem K xi n p b y y.property⟩
  map_one' := Subtype.ext (map_one (oldPull K xi n p))
  map_mul' a b := Subtype.ext (map_mul (oldPull K xi n p) (a : F) (b : F))
  map_zero' := Subtype.ext (map_zero (oldPull K xi n p))
  map_add' a b := Subtype.ext (map_add (oldPull K xi n p) (a : F) (b : F))
  commutes' c := Subtype.ext ((oldPull K xi n p).commutes c)

set_option maxHeartbeats 4000000 in
/-- Compatibility with both chart open immersions, contravariantly.
The two sides are restrictions of the same concrete field embedding. -/
theorem oldPull_chart_overlap_commutes (b : Bool) :
    (oldPullOverlapHom K xi n p b).comp
      (Subalgebra.inclusion (eulerChart_le_overlap K xi n b)) =
    (Subalgebra.inclusion (eulerChart_le_overlap K xi (n*p) b)).comp
      (oldPullChartHom K xi n p b) := by
  apply AlgHom.ext
  intro y
  apply Subtype.ext
  rfl

end
end PaperIIExternal.NormalizedEuler

#print axioms PaperIIExternal.NormalizedEuler.oldPull_hyperellipticV
#print axioms PaperIIExternal.NormalizedEuler.oldPull_chartU
#print axioms PaperIIExternal.NormalizedEuler.oldPull_chartV
#print axioms PaperIIExternal.NormalizedEuler.oldPull_chart_mem
#print axioms PaperIIExternal.NormalizedEuler.oldPullChartHom
#print axioms PaperIIExternal.NormalizedEuler.oldPull_overlap_mem
#print axioms PaperIIExternal.NormalizedEuler.oldPullOverlapHom
#print axioms PaperIIExternal.NormalizedEuler.oldPull_chart_overlap_commutes


/- The involution exchanges the two actual Euler affine charts.
The same restricted field homomorphism acts on their localizations,
so these maps are compatible with gluing and with the old-level map. -/
namespace PaperIIExternal.NormalizedEuler
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (N : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi N))]
local notation "E" => EulerField K xi N
local notation "U" => uCoordinate K xi N
local notation "V" => eulerHyperellipticV K xi N
local notation "x" => xCoordinate K xi N

theorem inversionHom_hyperellipticV (hxi : xi ≠ 0) (hN : N ≠ 0) :
    inversionHom K xi N hxi V = -V / U^N := by
  have hx := xCoordinate_ne_zero K xi N
  have hu := uCoordinate_ne_zero K xi N hN
  have hp : U^N ≠ 0 := pow_ne_zero _ hu
  have hc : algebraMap K E xi ≠ 0 := by
    intro h
    exact hxi ((algebraMap K E).injective (h.trans (map_zero _).symm))
  have ht : U^N / x = 1 + U^N - algebraMap K E xi*x := by
    apply (div_eq_iff hx).2
    linear_combination actual_euler_quadratic K xi N
  unfold eulerHyperellipticV
  simp only [map_sub, map_mul, map_add, map_one, map_ofNat,
    AlgHom.commutes, inversionHom_x, map_pow, inversionHom_u, inv_pow]
  calc
    _ = (2*(U^N/x)-(U^N+1))/U^N := by
      field_simp [hx,hc,hp]
      <;> ring
    _ = _ := by rw [ht]; ring

theorem inversionHom_chartU (hxi : xi ≠ 0) (b : Bool) :
    inversionHom K xi N hxi (eulerChartU K xi N b) =
      eulerChartU K xi N (!b) := by
  cases b
  · exact inversionHom_u K xi N hxi
  · change inversionHom K xi N hxi U⁻¹ = U
    rw [map_inv₀, inversionHom_u, inv_inv]

theorem inversionHom_chartV (hxi : xi ≠ 0) (hN : N ≠ 0) (b : Bool) :
    inversionHom K xi N hxi (eulerChartV K xi N b) =
      -eulerChartV K xi N (!b) := by
  cases b
  · change inversionHom K xi N hxi V = -(V/U^N)
    rw [inversionHom_hyperellipticV K xi N hxi hN, neg_div]
  · change inversionHom K xi N hxi (V/U^N) = -V
    rw [map_div₀, map_pow, inversionHom_u, inv_pow,
      inversionHom_hyperellipticV K xi N hxi hN]
    have hp : U^N ≠ 0 := pow_ne_zero _ (uCoordinate_ne_zero K xi N hN)
    field_simp [hp]

theorem inversionHom_chart_mem (hxi : xi ≠ 0) (hN : N ≠ 0) (b : Bool)
    (y : E) (hy : y ∈ eulerChart K xi N b) :
    inversionHom K xi N hxi y ∈ eulerChart K xi N (!b) := by
  let A := eulerChart K xi N (!b)
  have hu : eulerChartU K xi N (!b) ∈ A := Algebra.subset_adjoin (by simp)
  have hv : eulerChartV K xi N (!b) ∈ A := Algebra.subset_adjoin (by simp)
  have le : eulerChart K xi N b ≤ A.comap (inversionHom K xi N hxi) := by
    change Algebra.adjoin K _ ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change t ∈ ({eulerChartU K xi N b, eulerChartV K xi N b} : Set E) at ht
    change inversionHom K xi N hxi t ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rw [inversionHom_chartU]
      exact hu
    · rw [inversionHom_chartV K xi N hxi hN]
      exact A.neg_mem hv
  exact le hy

def eulerChartInversionHom (hxi : xi ≠ 0) (hN : N ≠ 0) (b : Bool) :
    eulerChart K xi N b →ₐ[K] eulerChart K xi N (!b) where
  toFun y := ⟨inversionHom K xi N hxi y,
    inversionHom_chart_mem K xi N hxi hN b y y.property⟩
  map_one' := Subtype.ext (map_one (inversionHom K xi N hxi))
  map_mul' a b := Subtype.ext (map_mul (inversionHom K xi N hxi) (a : E) (b : E))
  map_zero' := Subtype.ext (map_zero (inversionHom K xi N hxi))
  map_add' a b := Subtype.ext (map_add (inversionHom K xi N hxi) (a : E) (b : E))
  commutes' c := Subtype.ext ((inversionHom K xi N hxi).commutes c)

def eulerChartInversionEquiv (hxi : xi ≠ 0) (hN : N ≠ 0) :
    eulerChart K xi N false ≃ₐ[K] eulerChart K xi N true :=
  AlgEquiv.ofAlgHom
    (eulerChartInversionHom K xi N hxi hN false)
    (eulerChartInversionHom K xi N hxi hN true)
    (by
      apply AlgHom.ext
      intro y
      apply Subtype.ext
      exact DFunLike.congr_fun (inversionHom_square K xi N hxi) (y : E))
    (by
      apply AlgHom.ext
      intro y
      apply Subtype.ext
      exact DFunLike.congr_fun (inversionHom_square K xi N hxi) (y : E))

theorem inversionHom_overlap_mem (hxi : xi ≠ 0) (hN : N ≠ 0) (b : Bool)
    (y : E) (hy : y ∈ eulerChartOverlap K xi N b) :
    inversionHom K xi N hxi y ∈ eulerChartOverlap K xi N (!b) := by
  let A := eulerChartOverlap K xi N (!b)
  have hu : eulerChartU K xi N (!b) ∈ A := Algebra.subset_adjoin (by simp)
  have hi : (eulerChartU K xi N (!b))⁻¹ ∈ A := Algebra.subset_adjoin (by simp)
  have hv : eulerChartV K xi N (!b) ∈ A := Algebra.subset_adjoin (by simp)
  have le : eulerChartOverlap K xi N b ≤ A.comap (inversionHom K xi N hxi) := by
    change Algebra.adjoin K _ ≤ _
    apply Algebra.adjoin_le_iff.mpr
    intro t ht
    change t ∈ insert (eulerChartU K xi N b)
      (insert (eulerChartU K xi N b)⁻¹ ({eulerChartV K xi N b} : Set E)) at ht
    change inversionHom K xi N hxi t ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · rw [inversionHom_chartU]
      exact hu
    · rw [map_inv₀, inversionHom_chartU]
      exact hi
    · rw [inversionHom_chartV K xi N hxi hN]
      exact A.neg_mem hv
  exact le hy

def eulerOverlapInversionHom (hxi : xi ≠ 0) (hN : N ≠ 0) (b : Bool) :
    eulerChartOverlap K xi N b →ₐ[K] eulerChartOverlap K xi N (!b) where
  toFun y := ⟨inversionHom K xi N hxi y,
    inversionHom_overlap_mem K xi N hxi hN b y y.property⟩
  map_one' := Subtype.ext (map_one (inversionHom K xi N hxi))
  map_mul' a b := Subtype.ext (map_mul (inversionHom K xi N hxi) (a : E) (b : E))
  map_zero' := Subtype.ext (map_zero (inversionHom K xi N hxi))
  map_add' a b := Subtype.ext (map_add (inversionHom K xi N hxi) (a : E) (b : E))
  commutes' c := Subtype.ext ((inversionHom K xi N hxi).commutes c)

theorem eulerInversion_chart_overlap_commutes (hxi : xi ≠ 0) (hN : N ≠ 0) (b : Bool) :
    (eulerOverlapInversionHom K xi N hxi hN b).comp
      (Subalgebra.inclusion (eulerChart_le_overlap K xi N b)) =
    (Subalgebra.inclusion (eulerChart_le_overlap K xi N (!b))).comp
      (eulerChartInversionHom K xi N hxi hN b) := by
  apply AlgHom.ext
  intro y
  apply Subtype.ext
  rfl

end
end PaperIIExternal.NormalizedEuler

namespace PaperIIExternal.NormalizedEuler
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (n p : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi n))]
  [Fact (Irreducible (kummerPolynomial K xi (n*p)))]

theorem oldPullChart_inversion_commutes (hxi : xi ≠ 0) (hn : n ≠ 0)
    (hp : p ≠ 0) (b : Bool) :
    (eulerChartInversionHom K xi (n*p) hxi (Nat.mul_ne_zero hn hp) b).comp
      (oldPullChartHom K xi n p b) =
    (oldPullChartHom K xi n p (!b)).comp
      (eulerChartInversionHom K xi n hxi hn b) := by
  apply AlgHom.ext
  intro y
  apply Subtype.ext
  exact DFunLike.congr_fun (oldPull_inversion K xi n p hxi) (y : EulerField K xi n)

theorem oldPullOverlap_inversion_commutes (hxi : xi ≠ 0) (hn : n ≠ 0)
    (hp : p ≠ 0) (b : Bool) :
    (eulerOverlapInversionHom K xi (n*p) hxi (Nat.mul_ne_zero hn hp) b).comp
      (oldPullOverlapHom K xi n p b) =
    (oldPullOverlapHom K xi n p (!b)).comp
      (eulerOverlapInversionHom K xi n hxi hn b) := by
  apply AlgHom.ext
  intro y
  apply Subtype.ext
  exact DFunLike.congr_fun (oldPull_inversion K xi n p hxi) (y : EulerField K xi n)

end
end PaperIIExternal.NormalizedEuler

#print axioms PaperIIExternal.NormalizedEuler.inversionHom_hyperellipticV
#print axioms PaperIIExternal.NormalizedEuler.inversionHom_chartU
#print axioms PaperIIExternal.NormalizedEuler.inversionHom_chartV
#print axioms PaperIIExternal.NormalizedEuler.inversionHom_chart_mem
#print axioms PaperIIExternal.NormalizedEuler.eulerChartInversionHom
#print axioms PaperIIExternal.NormalizedEuler.eulerChartInversionEquiv
#print axioms PaperIIExternal.NormalizedEuler.inversionHom_overlap_mem
#print axioms PaperIIExternal.NormalizedEuler.eulerOverlapInversionHom
#print axioms PaperIIExternal.NormalizedEuler.eulerInversion_chart_overlap_commutes
#print axioms PaperIIExternal.NormalizedEuler.oldPullChart_inversion_commutes
#print axioms PaperIIExternal.NormalizedEuler.oldPullOverlap_inversion_commutes
