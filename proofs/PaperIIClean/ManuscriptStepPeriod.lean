import PaperIIClean.IntegratedPeriod37_39

/-! #6 and #36–39. Use the kernel of the given finite splitting
quotient for descent. The period lattice comparison and the finite-image
Hodge–Tate theorem are explicit inputs. The coefficient embedding is
independent of the embeddings of the local base field. -/
namespace PaperIIClean.Manuscript.LabelledOrdinary
open PaperIIClean.Manuscript.RaynaudPeriod
open scoped TensorProduct
noncomputable section
variable {F E K R G V Q : Type*} [Field F] [Field E] [Field K] [Field R] [CharZero R]
  [Algebra R F] [Group G] [Group Q] [Finite Q]
  [AddCommGroup V] [Module F V]

theorem period_and_ordinary_at_embedding
    (rho : Representation F G V) (pi : G →* Q) (hp : Function.Surjective pi)
    (chi : G →* F) (I : Subgroup G)
    (hdiff : ∀ h ∈ pi.ker, ∀ v, rho h v - v ∈
      Module13.characterSubspace (fun g => rho g) (pi.ker : Set G) chi)
    (hd : 0 < Module.finrank R F)
    {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (hrank : Module.finrank ℤ M = Module.finrank R F)
    (he : let Y := V ⧸ Module13.characterSubspace (fun g => rho g) (pi.ker : Set G) chi
          letI := Module.restrictScalars R F Y
          Nonempty (Y ≃ₗ[R] (R ⊗[ℤ] M)))
    (emb : F →+* E)
    (weights : (G →* Eˣ) → (K →+* E) → ℤ)
    (hHT : ∀ c : G →* Eˣ, (Set.range c).Finite → ∀ t, weights c t = 0) :
    let Y := V ⧸ Module13.characterSubspace (fun g => rho g) (pi.ker : Set G) chi
    letI := emb.toAlgebra
    Module.finrank F Y = 1 ∧ Module.finrank E (E ⊗[F] Y) = 1 ∧
      (∃ hn : ∀ g h : G, h ∈ pi.ker → g⁻¹*h*g ∈ pi.ker,
        (Set.range (descendedPeriodRepresentation rho pi.ker chi hn)).Finite ∧
        (Set.range (fun i : I =>
          descendedPeriodRepresentation rho pi.ker chi hn (i : G))).Finite) ∧
      ordinaryAtCoefficientEmbedding emb rho weights := by
  let Y := V ⧸ Module13.characterSubspace (fun g => rho g) (pi.ker : Set G) chi
  letI : Module R Y := Module.restrictScalars R F Y
  letI := emb.toAlgebra
  have hn : ∀ g h : G, h ∈ pi.ker → g⁻¹*h*g ∈ pi.ker := by
    intro g h hh
    change pi h = 1 at hh
    change pi (g⁻¹*h*g) = 1
    rw [map_mul, map_mul, map_inv, hh, mul_one, inv_mul_cancel]
  have hk : ∀ g, pi g = 1 → g ∈ pi.ker := fun _ h => h
  have hy : Module.finrank R Y = Module.finrank R F := by
    obtain ⟨e⟩ : Nonempty (Y ≃ₗ[R] (R ⊗[ℤ] M)) := he
    rw [e.finrank_eq, Module.finrank_baseChange, hrank]
  obtain ⟨hF,hE,hDO⟩ := rank_and_ordinary_of_same_period
    (R := R) rho pi.ker chi hn hdiff hd hy pi hp hk weights hHT
  exact ⟨hF,hE,⟨hn,constructed_period_finite_and_inertia
    rho pi.ker chi hn hdiff pi hp hk I⟩,hDO⟩

end
end PaperIIClean.Manuscript.LabelledOrdinary
