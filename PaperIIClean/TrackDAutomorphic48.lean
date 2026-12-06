import PaperIIClean.Batch9Candidates
import PaperIIClean.ResidualFrobeniusDensity

/-! Track D: compose the two actual representation comparisons at the
selected coefficient place and promote at all other places. The
automorphic representations and their attached Galois systems must
come from the cited lifting, duality and twisting theorems. -/
namespace PaperIIClean.Manuscript.Promotion
noncomputable section
variable {I J G E F : Type*} [Group G] [TopologicalSpace G]
  [Field E] [Field F]
variable (K : J → Type*) [∀ j, Field (K j)] [∀ j, TopologicalSpace (K j)]
  [∀ j, IsTopologicalRing (K j)] [∀ j, T2Space (K j)]

theorem promotion_from_two_source_comparisons
    (good : J → Set I) (P Q : I → Polynomial E)
    (f : E →+* F) (g : ∀ j, E →+* K j) (fr : I → G)
    (rho0 mid0 tau0 : Representation F G (F × F))
    (rho tau : ∀ j, Representation (K j) G (K j × K j))
    (e1 e2 : (F × F) ≃ₗ[F] (F × F))
    (h1 : ∀ a x, mid0 a (e1 x) = e1 (tau0 a x))
    (h2 : ∀ a x, rho0 a (e2 x) = e2 (mid0 a x))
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
  have he : ∀ a x, rho0 a ((e1.trans e2) x) = (e1.trans e2) (tau0 a x) := by
    intro a x
    change rho0 a (e2 (e1 x)) = e2 (e1 (tau0 a x))
    rw [h2, h1]
  exact promotion_all_coefficient_places K good P Q f g fr rho0 tau0 rho tau
    (e1.trans e2) he ha hb hr ht hcontR hcontT hssR hssT hChebotarev hCBN

end
end PaperIIClean.Manuscript.Promotion
#print axioms PaperIIClean.Manuscript.Promotion.promotion_from_two_source_comparisons
