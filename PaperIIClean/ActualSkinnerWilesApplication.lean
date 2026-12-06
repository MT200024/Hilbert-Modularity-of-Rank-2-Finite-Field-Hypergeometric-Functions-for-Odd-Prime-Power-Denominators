import PaperIIClean.CertificationLifting45_46

/-! #45: use the topology of the principal-unit group in condition
(iv). Once the powers of the maximal ideal are proved to be a
neighborhood basis and the quotient is continuous, every discrete
finite quotient is a p-group. Actual Galois/lifting inputs remain
separately tracked; no automorphy conclusion is postulated. -/
namespace PaperIIClean.Manuscript.LiftingDeductions
noncomputable section
variable {R : Type*} [CommRing R]
variable (I : Ideal R) (p : ℕ)
variable [TopologicalSpace (Module20.principalUnits I)]

theorem principal_units_continuous_discrete_quotient
    (hp : (p : R) ∈ I)
    (hbase : ∀ U : Set (Module20.principalUnits I), IsOpen U →
      1 ∈ U → ∃ n, (Module20.principalLayer I n : Set (Module20.principalUnits I)) ⊆ U)
    {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (f : Module20.principalUnits I →* Q)
    (hcont : Continuous f) (hf : Function.Surjective f) : IsPGroup p Q := by
  have ho : IsOpen (f ⁻¹' ({1} : Set Q)) :=
    (isOpen_discrete ({1} : Set Q)).preimage hcont
  have hmem : (1 : Module20.principalUnits I) ∈ f ⁻¹' ({1} : Set Q) := by simp
  obtain ⟨n,hn⟩ := hbase _ ho hmem
  exact Module20.quotient_of_principal_units_pgroup I p hp f hf
    ⟨n,fun x hx => by simpa using hn hx⟩

end
end PaperIIClean.Manuscript.LiftingDeductions
#print axioms PaperIIClean.Manuscript.LiftingDeductions.principal_units_continuous_discrete_quotient
