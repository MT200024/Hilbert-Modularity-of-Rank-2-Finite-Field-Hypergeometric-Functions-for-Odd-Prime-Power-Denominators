import PaperIIClean.AssemblyToricThresholds
import PaperIIClean.IntegratedPeriod37_39

/-! Both cusp branches deliver the same toric tower. Spell out the
comparison data needed on that tower, without an ordinarity premise. -/
namespace PaperIIClean.Manuscript.ToricAssembly
open Polynomial WithZero NumberField IsDedekindDomain
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ValuativeRel
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (z : K) (xi : ℚ)
local notation "T" => AlgebraicClosure ℚ_[p]
local notation "P₀" => Module42.manuscriptBranch ℚ_[p] (p^a) xi
local notation "L" => ℚ_[p]

open PaperIIClean.Manuscript.LabelledOrdinary
open scoped TensorProduct
set_option maxHeartbeats 12000000
variable {F E K₀ R G V Q : Type*} [Field F] [Field E] [Field K₀] [Field R]
  [Algebra R F] [Group G] [Group Q] [Finite Q] [AddCommGroup V] [Module F V]

theorem either_cusp_toric_tower
    (H : Lemma34LiteratureInputs.{0})
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap L T)))
    (hn : -WithZero.log (u (p : T)) = 1)
    (hz : IsPrimitiveRoot z (p^a))
    (hxi : xi ≠ 0) (hxi1 : xi ≠ 1) (ha : 1 ≤ a)
    (hcase : (5 ≤ p ∧
      (2*(a : ℚ)+1 ≤ (padicValRat p xi : ℚ) ∨
       2*(a : ℚ)+1 ≤ (padicValRat p (1-xi) : ℚ))) ∨
      (p = 3 ∧ 2 ≤ a ∧
      (2*(a : ℚ)+2 ≤ (padicValRat p xi : ℚ) ∨
       2*(a : ℚ)+2 ≤ (padicValRat p (1-xi) : ℚ))))
    (J B : AbelianVarietyData L)
    (hjac : ∀ (g : ℕ) (hd : (P₀).natDegree = 2*g+2), (P₀).Separable →
      Nonempty (PointedJacobian (Over.mk (gluedCurveStructure L (p^a) g xi hd))
        (dicksonPoint p a xi g hd) J))
    (ddmm : DDMMOnDickson p a xi u J)
    (hfactor : ∀ S : ToricStage J, Nonempty (FactorAtStage (B := B) S)) :
    ∃ S : ToricStage J, Nonempty (FactorToricTower (B := B) S) := by
  have ho : Odd p := by
    have h : Nat.Prime p := Fact.out
    apply h.odd_of_ne_two
    rcases hcase with ⟨hp,_⟩ | ⟨hp,_⟩ <;> omega
  rcases hcase with ⟨hp,hk⟩ | ⟨hp,ha',hk⟩
  · exact deep_toric30_candidate p a z xi H u hbase hn hz ho hxi hxi1 ha hp hk
      J B hjac ddmm hfactor
  · exact ternary_toric33_candidate p a z xi H u hbase hn hz ho hxi hxi1 hp ha' hk
      J B hjac ddmm hfactor

theorem ordinary_from_toric_period_comparison
    (J B : AbelianVarietyData L)
    (ht : ∃ S : ToricStage J, Nonempty (FactorToricTower (B := B) S))
    (rho : Representation F G V) (pi : G →* Q) (hp : Function.Surjective pi)
    (chi : G →* F) (hd : 0 < Module.finrank R F)
    (hcompare : ∀ (S : ToricStage J) (D : FactorToricTower (B := B) S),
      D.S.redB.toricRank = D.factor.Bext.dim →
      (∀ h ∈ pi.ker, ∀ v, rho h v - v ∈
        Module13.characterSubspace (fun g => rho g) (pi.ker : Set G) chi) ∧
      (let Y := V ⧸ Module13.characterSubspace (fun g => rho g) (pi.ker : Set G) chi
       letI := Module.restrictScalars R F Y
       Module.finrank R Y = Module.finrank R F))
    (weights : (G →* Eˣ) → (K₀ →+* E) → ℤ)
    (hHT : ∀ c : G →* Eˣ, (Set.range c).Finite → ∀ t, weights c t = 0) :
    ∀ emb : F →+* E, ordinaryAtCoefficientEmbedding emb rho weights := by
  obtain ⟨S,⟨D⟩⟩ := ht
  obtain ⟨hdiff,hy⟩ := hcompare S D D.rank_eq
  have hn : ∀ g h : G, h ∈ pi.ker → g⁻¹*h*g ∈ pi.ker := by
    intro g h hh
    change pi h = 1 at hh
    change pi (g⁻¹*h*g) = 1
    rw [map_mul, map_mul, map_inv, hh, mul_one, inv_mul_cancel]
  intro emb
  letI := emb.toAlgebra
  exact (rank_and_ordinary_of_same_period (R := R) rho pi.ker chi hn hdiff hd hy
    pi hp (fun _ h => h) weights hHT).2.2

end
end PaperIIClean.Manuscript.ToricAssembly
