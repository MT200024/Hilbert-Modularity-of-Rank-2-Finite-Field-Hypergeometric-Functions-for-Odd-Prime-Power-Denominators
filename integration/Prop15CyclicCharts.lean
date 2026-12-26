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
