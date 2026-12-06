import PaperIIClean.ParallelDual19

/-! #19: transfer Weil purity from the ambient cohomological action
along an injective intertwiner; apply the weight obstruction and its
dual on the same rank-two factor. Actual cohomology and classification
of the de Rham line remain literature correspondence inputs. -/
namespace PaperIIClean.Manuscript.PurityObstruction
variable {E G V W : Type*} [Field E] [Group G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup W] [Module E W]

theorem factor_and_dual_irreducible_from_ambient_purity
    (rho : Representation E G V) (ambient : Representation E G W)
    (i : V →ₗ[E] W) (hi : Function.Injective i)
    (heq : ∀ g v, i (rho g v) = ambient g (i v))
    (rhoD : Representation E G (Module.Dual E V))
    (hdual : ∀ g (f : Module.Dual E V) v,
      rhoD g f v = f (rho g⁻¹ v))
    (hr : Module.finrank E V = 2)
    (fr : G) (q : ℝ) (hq : 1 < q) (absVal : E → ℝ)
    (hpurity : ∀ w : W, w ≠ 0 → ∀ t : E,
      ambient fr w = t • w → (absVal t)^2 = q)
    (hclassification : ∀ (v : V) (chi : G →* E), v ≠ 0 →
      (∀ g, rho g v = chi g • v) →
      ∃ n : ℤ, absVal (chi fr) = q ^ (-n)) :
    (∀ S : Submodule E V, (∀ g v, v ∈ S → rho g v ∈ S) →
      S = ⊥ ∨ S = ⊤) ∧
    (∀ S : Submodule E (Module.Dual E V),
      (∀ g v, v ∈ S → rhoD g v ∈ S) → S = ⊥ ∨ S = ⊤) := by
  have hpur : ∀ v : V, v ≠ 0 → ∀ t : E,
      rho fr v = t • v → (absVal t)^2 = q := by
    intro v hv t ht
    apply hpurity (i v) (fun hz => hv (hi (hz.trans (map_zero i).symm))) t
    rw [← heq, ht, map_smul]
  have hirr := rank_two_irreducible_from_purity rho hr fr q hq absVal hpur hclassification
  exact ⟨hirr, contragredient_irreducible_rank_two rho rhoD hdual hr hirr⟩

end PaperIIClean.Manuscript.PurityObstruction
#print axioms PaperIIClean.Manuscript.PurityObstruction.factor_and_dual_irreducible_from_ambient_purity
