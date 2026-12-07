import PaperIIClean.CompletedCuspParity
import PaperIIClean.Focused34ToricFactor

/-! Assembly of #30/#33/#35. All reduction objects are the actual
group schemes and finite local extensions of the #34 construction.
Jacobian representability, DDMM and Mumford-Raynaud remain literature
inputs; the manuscript primitive-factor identification is not a
literature input and must be discharged separately. -/
namespace PaperIIClean.Manuscript.ToricAssembly
open Polynomial WithZero NumberField IsDedekindDomain
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped ValuativeRel
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.ToricGeometry
noncomputable section
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 2048

section Local
variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Potential total toricity on a specified abelian variety, with
actual finite local extension and Neron identity component. -/
structure ToricStage (A : AbelianVarietyData K) where
  E : LocalExtension K
  Aext : AbelianVarietyData E.ext.fieldType
  baseIso : (groupBaseChange (algebraMap K E.ext.fieldType)).obj A.G ≅ Aext.G
  red : GeometricReduction Aext
  exactRed : SemiabelianExact red
  fullRank : red.toricRank = Aext.dim

/-- Factor transport is a separate geometric premise, with the
base-changed factor and its maps, not a statement about reduction. -/
structure FactorAtStage {J B : AbelianVarietyData K} (T : ToricStage J) where
  Bext : AbelianVarietyData T.E.ext.fieldType
  baseIso : (groupBaseChange (algebraMap K T.E.ext.fieldType)).obj B.G ≅ Bext.G
  subquotient : IsAbelianSubquotient T.Aext Bext

/-- The actual two additional finite extensions and split special
fibre furnished by the reviewed #34 proof. The initial base change
and the factor identification are retained in the output. -/
structure FactorToricTower {J B : AbelianVarietyData K} (T : ToricStage J) where
  factor : FactorAtStage (B := B) T
  S : GeometricCommonStage T.Aext factor.Bext
  exactRed : SemiabelianExact S.redB
  rank_eq : S.redB.toricRank = factor.Bext.dim
  abelian_zero : S.redB.abelianQuotient.dim = 0
  torusIso : Nonempty (S.redB.torus ≅ S.redB.identity.component)
  E : LocalExtension S.extension.ext.fieldType
  unramified : unramifiedIntegers E
  D : IdentityBaseChangeData S.redB E
  split : splitCoordinates factor.Bext.dim D.reduction.identity.component

/-- Reuse #34 at the very same stage provided by the cited reduction
theorem. No toricity of B is an input. -/
theorem factor_toric_tower (H : Lemma34LiteratureInputs.{u})
    {J B : AbelianVarietyData K} (T : ToricStage J)
    (F : FactorAtStage (B := B) T) :
    Nonempty (FactorToricTower (B := B) T) := by
  obtain ⟨S,he,hr,ha,hi,E,hu,D,hs⟩ :=
    lemma34_certification_candidate H T.red T.exactRed T.fullRank F.subquotient
  exact ⟨{
    factor := F
    S := S
    exactRed := he
    rank_eq := hr
    abelian_zero := ha
    torusIso := hi
    E := E
    unramified := hu
    D := D
    split := hs }⟩

/-- #35 deduction after the actual Mumford-Raynaud input has produced
the Jacobian's finite toric stage. The identification of the Euler
Jacobian and its primitive factor is still separate. -/
theorem mumford_factor_stage_deduction (H : Lemma34LiteratureInputs.{u})
    {J B : AbelianVarietyData K}
    (hRaynaud : Nonempty (ToricStage J))
    (hfactor : ∀ T : ToricStage J, Nonempty (FactorAtStage (B := B) T)) :
    ∃ T : ToricStage J, Nonempty (FactorToricTower (B := B) T) := by
  obtain ⟨T⟩ := hRaynaud
  obtain ⟨F⟩ := hfactor T
  exact ⟨T, factor_toric_tower H T F⟩
end Local

/-- Pointed Jacobian identification by the Abel-map universal property
on actual schemes over K, not an arbitrary label or numerical genus.
Existence and comparison to Picard representability are separate. -/
structure PointedJacobian {K : Type u} [Field K]
    (C : Over (Spec (CommRingCat.of K)))
    (b : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ C)
    (J : AbelianVarietyData K) where
  abel : C ⟶ J.G.X
  pointed : b ≫ abel = toUnit _ ≫ η[J.G.X]
  universal : ∀ (A : AbelianVarietyData K) (f : C ⟶ A.G.X),
    b ≫ f = toUnit _ ≫ η[A.G.X] →
    ∃! h : J.G ⟶ A.G, abel ≫ (CommGrp.forget _).map h = f

section Padic
variable {K : Type} [Field K] [NumberField K]
variable (p a : ℕ) [Fact (Nat.Prime p)] (z : K) (xi : ℚ)
local notation "T" => AlgebraicClosure ℚ_[p]
local notation "P" => Module42.manuscriptBranch T (p^a) xi
local notation "P₀" => Module42.manuscriptBranch ℚ_[p] (p^a) xi
local notation "L" => ℚ_[p]

/-- A concrete rational branch point of the verified glued curve. -/
def dicksonPoint (g : ℕ) (hd : (P₀).natDegree = 2*g+2) :
    Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶
      Over.mk (gluedCurveStructure L (p^a) g xi hd) :=
  Over.homMk (curveBranchBasePoint L (p^a) g xi hd)
    (curve_branch_base_point_section L (p^a) g xi hd)

/-- DDMM D2 specialized to the actual glued Dickson model. The
hypothesis is the root-cluster criterion, NOT either deep-cusp
condition. The pointed Jacobian, genus, separability, smoothness,
properness and full root set all refer to the same curve. -/
def DDMMOnDickson (u : Valuation T ℚᵐ⁰)
    (J : AbelianVarietyData L) : Prop :=
  ∀ (g : ℕ) (hd : (P₀).natDegree = 2*g+2),
    (P₀).Separable → 2 ≤ g →
    IsIntegral (gluedQuotientCurve L (p^a) g xi hd) →
    Smooth (gluedCurveStructure L (p^a) g xi hd) →
    IsProper (gluedCurveStructure L (p^a) g xi hd) →
    actualCurveHOneDimension L (p^a) g xi hd = g →
    Nonempty (PointedJacobian (Over.mk (gluedCurveStructure L (p^a) g xi hd))
      (dicksonPoint p a xi g hd) J) →
    ∀ R : Finset T, (∀ y : T, (P).eval y = 0 ↔ y ∈ R) →
    R.card = p^a+1 →
    (∀ C : Finset T, Module34.IsCluster u R C →
      ((Module41.allChildren u R C).filter (fun S => S.card % 2 = 1)).card ≤ 2) →
    Nonempty (ToricStage J)

/-- The exact two-cusp arithmetic and actual smooth proper genus
theorem supplies the entire input to DDMM D2. The primitive factor
transport is the open original geometric construction #15/#16. -/
theorem dickson_toric_assembly
    (H : Lemma34LiteratureInputs.{0})
    (u : Valuation T ℚᵐ⁰)
    (hbase : (Padic.mulValuation (p := p)).IsEquiv
      (u.comap (algebraMap L T)))
    (hn : -WithZero.log (u (p : T)) = 1)
    (hz : IsPrimitiveRoot z (p^a)) (ho : Odd p)
    (hxi : xi ≠ 0) (hxi1 : xi ≠ 1) (hN : 5 ≤ p^a)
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
  obtain ⟨hs,g,hd,hg,_,hi,hsm,hpr,hgen,R,hr,hcard,hpar⟩ :=
    Module42.ddmm_actual_padic_curve_genus_prerequisites p a z xi
      u hbase hn hz ho hxi hxi1 hN hcase
  have ht := ddmm g hd hs hg hi hsm hpr hgen (hjac g hd hs) R hr hcard hpar
  exact mumford_factor_stage_deduction H ht hfactor

end Padic
end
end PaperIIClean.Manuscript.ToricAssembly
#print axioms PaperIIClean.Manuscript.ToricAssembly.factor_toric_tower
#print axioms PaperIIClean.Manuscript.ToricAssembly.mumford_factor_stage_deduction
#print axioms PaperIIClean.Manuscript.ToricAssembly.dicksonPoint
#print axioms PaperIIClean.Manuscript.ToricAssembly.dickson_toric_assembly
