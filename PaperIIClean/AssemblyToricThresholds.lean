import PaperIIClean.AssemblyToric30_33_35

/-! Separate manuscript cusp conditions from the shared DDMM assembly.
The bound N >= 5 is proved from the prime/exponent assumptions.
The original geometric factor identification remains explicit. -/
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

theorem deep_toric30_candidate
    (H : Lemma34LiteratureInputs.{0})
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap L T)))
    (hn : -WithZero.log (u (p : T)) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    (hxi : xi ≠ 0) (hxi1 : xi ≠ 1)
    (ha : 1 ≤ a) (hp : 5 ≤ p)
    (hk : 2*(a : ℚ)+1 ≤ (padicValRat p xi : ℚ) ∨
          2*(a : ℚ)+1 ≤ (padicValRat p (1-xi) : ℚ))
    (J B : AbelianVarietyData L)
    (hjac : ∀ (g : ℕ) (hd : (P₀).natDegree = 2*g+2), (P₀).Separable →
      Nonempty (PointedJacobian (Over.mk (gluedCurveStructure L (p^a) g xi hd))
        (dicksonPoint p a xi g hd) J))
    (ddmm : DDMMOnDickson p a xi u J)
    (hfactor : ∀ S : ToricStage J, Nonempty (FactorAtStage (B := B) S)) :
    ∃ S : ToricStage J, Nonempty (FactorToricTower (B := B) S) := by
  have hN : 5 ≤ p^a := by
    have hpos : 0 < p := by omega
    obtain ⟨b,hb⟩ : ∃ b : ℕ, a = b+1 := ⟨a-1,by omega⟩
    have hpow : 0 < p^b := pow_pos hpos _
    calc
      5 ≤ p := hp
      _ = 1*p := by simp
      _ ≤ p^b*p := Nat.mul_le_mul_right p (by omega)
      _ = p^a := by rw [hb,pow_succ]
  exact dickson_toric_assembly p a z xi H u hbase hn hz ho hxi hxi1 hN
    (Or.inl ⟨hp,hk⟩) J B hjac ddmm hfactor

theorem ternary_toric33_candidate
    (H : Lemma34LiteratureInputs.{0})
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap L T)))
    (hn : -WithZero.log (u (p : T)) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    (hxi : xi ≠ 0) (hxi1 : xi ≠ 1)
    (hp : p = 3) (ha : 2 ≤ a)
    (hk : 2*(a : ℚ)+2 ≤ (padicValRat p xi : ℚ) ∨
          2*(a : ℚ)+2 ≤ (padicValRat p (1-xi) : ℚ))
    (J B : AbelianVarietyData L)
    (hjac : ∀ (g : ℕ) (hd : (P₀).natDegree = 2*g+2), (P₀).Separable →
      Nonempty (PointedJacobian (Over.mk (gluedCurveStructure L (p^a) g xi hd))
        (dicksonPoint p a xi g hd) J))
    (ddmm : DDMMOnDickson p a xi u J)
    (hfactor : ∀ S : ToricStage J, Nonempty (FactorAtStage (B := B) S)) :
    ∃ S : ToricStage J, Nonempty (FactorToricTower (B := B) S) := by
  have hN : 5 ≤ p^a := by
    have hb : a = (a-2)+2 := by omega
    have hpos : 0 < p := by omega
    have hpow : 0 < p^(a-2) := pow_pos hpos _
    calc
      5 ≤ p^2 := by rw [hp]; decide
      _ = 1*p^2 := by simp
      _ ≤ p^(a-2)*p^2 := Nat.mul_le_mul_right (p^2) (by omega)
      _ = p^a := by rw [← pow_add, show (a-2)+2 = a by omega]
  exact dickson_toric_assembly p a z xi H u hbase hn hz ho hxi hxi1 hN
    (Or.inr ⟨hp,ha,hk⟩) J B hjac ddmm hfactor

end
end PaperIIClean.Manuscript.ToricAssembly
#print axioms PaperIIClean.Manuscript.ToricAssembly.deep_toric30_candidate
#print axioms PaperIIClean.Manuscript.ToricAssembly.ternary_toric33_candidate
