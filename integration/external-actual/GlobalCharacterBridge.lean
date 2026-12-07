import Nyll.ClassFieldTheory.Theorems.GlobalClassFieldTheory.FiniteAbelianGlobalReciprocity
import Nyll.ClassFieldTheory.Theorems.GlobalClassFieldTheory.MaximalAbelianGlobalArtin
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.Characters
import Nyll.ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocity

/-! Paper II #19/#45/#48. Actual Artin map, not a postulated surjection.
Transfer character equality and image through the specified Artin map.
Finite-level arithmetic Frobenius normalization is kept separate from
the global character correspondence's geometric convention.
Local algebraicity and identification with the actual invariant line
remain necessary for the rank-one classification. -/
open scoped NumberField
open NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity

namespace PaperIIExternal
variable (K : Type*) [Field K] [NumberField K]
variable {A : Type*} [Group A] [TopologicalSpace A]
  [IsTopologicalGroup A] [TotallyDisconnectedSpace A]

theorem actual_global_character_range
    (chi : Field.absoluteGaloisGroupAbelianization K →ₜ* A) :
    Set.range (mathlibGlobalCharacterEquiv K chi) = Set.range chi := by
  ext a
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨mathlibGlobalArtin K c,rfl⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨c,hc⟩ := mathlibGlobalArtin_surjective K g
    exact ⟨c,congrArg chi hc⟩

theorem actual_global_character_equal
    (chi psi : Field.absoluteGaloisGroupAbelianization K →ₜ* A)
    (h : ∀ c, chi (mathlibGlobalArtin K c) = psi (mathlibGlobalArtin K c)) :
    chi = psi := by
  apply ContinuousMonoidHom.ext
  intro g
  obtain ⟨c,rfl⟩ := mathlibGlobalArtin_surjective K g
  exact h c

theorem actual_global_character_finite_image
    (chi : Field.absoluteGaloisGroupAbelianization K →ₜ* A)
    (h : (Set.range (mathlibGlobalCharacterEquiv K chi)).Finite) :
    (Set.range chi).Finite := by
  rw [actual_global_character_range K chi] at h
  exact h

/-- The equality with a norm power times a finite correction transfers
from the actual idelic Artin map to the abelianized Galois group.
Local algebraicity and finiteness of the corrected idelic character
are separate premises to be established for the manuscript line. -/
theorem actual_norm_correction_transfer
    (chi normChar eta : Field.absoluteGaloisGroupAbelianization K →ₜ* A)
    (h : ∀ c, chi (mathlibGlobalArtin K c) =
      normChar (mathlibGlobalArtin K c) * eta (mathlibGlobalArtin K c))
    (hfin : (Set.range (mathlibGlobalCharacterEquiv K eta)).Finite) :
    (∀ g, chi g = normChar g * eta g) ∧ (Set.range eta).Finite := by
  refine ⟨?_, actual_global_character_finite_image K eta hfin⟩
  intro g
  obtain ⟨c,rfl⟩ := mathlibGlobalArtin_surjective K g
  exact h c

variable (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L]

theorem actual_finite_ray_character (chi : (L ≃ₐ[K] L) →* A) :
    ∃ D : ClassFieldTheory.FiniteAbelianReciprocityData K L,
      (Set.range (chi.comp D.artin) = Set.range chi) ∧
      (∀ (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ D.modulus.finitePart.support)
          (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.LiesOver v.asIdeal),
        (chi.comp D.artin) (ClassFieldTheory.rayClassOfFinitePrime D.modulus v hv) =
          chi (ClassFieldTheory.arithmeticFrobeniusAt (K := K) w)) := by
  obtain ⟨D⟩ := ClassFieldTheory.finiteAbelianGlobalReciprocity K L
  refine ⟨D,?_,?_⟩
  · ext a
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨D.artin c,rfl⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨c,hc⟩ := D.artin_surjective g
      exact ⟨c,congrArg chi hc⟩
  · intro v hv w hw
    change chi (D.artin _) = _
    rw [D.artin_frobenius v hv w hw]

end PaperIIExternal
#print axioms PaperIIExternal.actual_global_character_range
#print axioms PaperIIExternal.actual_global_character_equal
#print axioms PaperIIExternal.actual_global_character_finite_image
#print axioms PaperIIExternal.actual_finite_ray_character
#print axioms GlobalClassFieldTheory.Reciprocity.mathlibGlobalCharacterEquiv
#print axioms ClassFieldTheory.finiteAbelianGlobalReciprocity
#print axioms ClassFieldTheory.maximalAbelianGlobalArtin
#print axioms ClassFieldTheory.topologicalGlobalReciprocity
#print axioms ClassFieldTheory.finiteAbelianLocalReciprocity

#print axioms PaperIIExternal.actual_norm_correction_transfer
