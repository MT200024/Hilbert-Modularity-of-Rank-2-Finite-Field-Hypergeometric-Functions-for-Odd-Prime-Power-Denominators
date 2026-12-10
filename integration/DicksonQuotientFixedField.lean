import PaperIIClean.DicksonQuadraticCoefficient
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic

/-! Proposition #15, prop:Dickson-quotient, manuscript lines 1148–1236.
Field-level proof with the exact Euler quadratic equation and involution.
The hypotheses on the field generators and the involution must subsequently
be proved for the actual normalized Euler function field. This module is
not a manuscript certificate or an assumed geometric quotient. -/
namespace PaperIIExternal.DicksonQuotient
open Polynomial
noncomputable section
universe u

variable {E : Type u} [Field E]

def eulerV (xi x U : E) (k : ℕ) : E :=
  2*xi*x-(1+U^(2*k+1))

def quotientZ (U : E) : E := U+U⁻¹

def quotientW (U V : E) (k : ℕ) : E :=
  V*(U-1)/U^(k+1)

theorem euler_discriminant (xi x U : E) (k : ℕ)
    (h : xi*x^2-(1+U^(2*k+1))*x+U^(2*k+1)=0) :
    (eulerV xi x U k)^2 =
      (U^(2*k+1))^2+2*(1-2*xi)*U^(2*k+1)+1 := by
  unfold eulerV
  linear_combination 4*xi*h

theorem euler_involution_discriminant (xi x U : E) (k : ℕ)
    (hx : x ≠ 0) (hu : U ≠ 0) (hxi : xi ≠ 0)
    (h : xi*x^2-(1+U^(2*k+1))*x+U^(2*k+1)=0) :
    eulerV xi (xi*x)⁻¹ U⁻¹ k = -eulerV xi x U k / U^(2*k+1) := by
  unfold eulerV
  rw [inv_pow]
  have hp : U^(2*k+1) ≠ 0 := pow_ne_zero _ hu
  have ht : U^(2*k+1)/x = 1+U^(2*k+1)-xi*x := by
    apply (div_eq_iff hx).2
    linear_combination h
  calc
    2*xi*(xi*x)⁻¹-(1+(U^(2*k+1))⁻¹) =
        (2*(U^(2*k+1)/x)-(U^(2*k+1)+1))/U^(2*k+1) := by
          field_simp [hx,hxi,hp]
          <;> ring
    _ = -(2*xi*x-(1+U^(2*k+1)))/U^(2*k+1) := by rw [ht]; ring

theorem quotient_z_invariant (tau : E ≃+* E) (U : E)
    (hU : tau U = U⁻¹) :
    tau (quotientZ U) = quotientZ U := by
  simp [quotientZ,map_add,map_inv₀,hU,add_comm]

theorem quotient_w_invariant (tau : E ≃+* E) (U V : E) (k : ℕ)
    (hu : U ≠ 0) (hU : tau U = U⁻¹)
    (hV : tau V = -V/U^(2*k+1)) :
    tau (quotientW U V k) = quotientW U V k := by
  unfold quotientW
  rw [map_div₀,map_mul,map_sub,map_one,map_pow,hU,hV,inv_pow]
  have hpower : U^(2*k+1) = (U^k)^2*U := by
    calc
      U^(2*k+1) = U^(k*2+1) := congrArg (fun j : ℕ => U^j) (by omega)
      _ = (U^k)^2*U := by rw [pow_succ, pow_mul]
  rw [hpower, pow_succ]
  field_simp [hu,pow_ne_zero k hu]
  <;> ring

theorem dickson_quotient_equation (xi U V : E) (k : ℕ) (hu : U ≠ 0)
    (hv : V^2=(U^(2*k+1))^2+2*(1-2*xi)*U^(2*k+1)+1) :
    (quotientW U V k)^2 =
      (quotientZ U-2)*((PaperIIClean.Module26.D E (2*k+1)).eval (quotientZ U)+2-4*xi) := by
  have hp : U^(2*k+1) ≠ 0 := pow_ne_zero _ hu
  have hV : V^2/U^(2*k+1) = U^(2*k+1)+(U^(2*k+1))⁻¹+2-4*xi := by
    rw [hv]
    field_simp [hp]
    <;> ring
  have hZ : (U-1)^2/U = quotientZ U-2 := by
    unfold quotientZ
    field_simp [hu]
    <;> ring
  have hW : (quotientW U V k)^2 = (V^2/U^(2*k+1))*((U-1)^2/U) := by
    unfold quotientW
    have he : U^(2*k+1) = (U^k)^2*U := by
      calc
        U^(2*k+1) = U^(k*2+1) := congrArg (fun j : ℕ => U^j) (by omega)
        _ = (U^k)^2*U := by rw [pow_succ, pow_mul]
    rw [he,pow_succ]
    field_simp [hu,pow_ne_zero k hu]
    <;> ring
  rw [hW,hV,hZ]
  unfold quotientZ
  rw [PaperIIClean.Module26.D_eval U hu, inv_pow]
  ring

/-- Exact fixed-field argument: a moved quadratic generator over K forces
the extension to have degree two, so the fixed intermediate field is K.
In particular this is not just a polynomial invariant calculation. -/
theorem quadratic_generator_fixed_field {K : Type u} [Field K] [Algebra K E]
    (tau : E ≃ₐ[K] E) (U : E) (p : Polynomial K)
    (hp : p.Monic) (hd : p.natDegree = 2) (hr : aeval U p = 0)
    (hgen : IntermediateField.adjoin K ({U} : Set E) = ⊤)
    (hmove : tau U ≠ U) :
    Module.finrank K E = 2 ∧
      ∀ y : E, tau y = y ↔ y ∈ Set.range (algebraMap K E) := by
  have hi : IsIntegral K U := ⟨p,hp,hr⟩
  letI : FiniteDimensional K (IntermediateField.adjoin K ({U} : Set E)) :=
    IntermediateField.adjoin.finiteDimensional hi
  have hle : Module.finrank K (IntermediateField.adjoin K ({U} : Set E)) ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hi, ← hd]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K U hr) hp.ne_zero
  have hne : Module.finrank K (IntermediateField.adjoin K ({U} : Set E)) ≠ 1 := by
    intro h
    have hm : U ∈ (⊥ : IntermediateField K E) :=
      IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hm
    apply hmove
    rw [← hc,tau.commutes]
  have hpos : 0 < Module.finrank K (IntermediateField.adjoin K ({U} : Set E)) :=
    Module.finrank_pos
  have htwo : Module.finrank K (IntermediateField.adjoin K ({U} : Set E)) = 2 := by omega
  rw [hgen,IntermediateField.finrank_top'] at htwo
  letI : IsSimpleOrder (IntermediateField K E) :=
    IntermediateField.isSimpleOrder_of_finrank_prime K E (by rw [htwo]; exact Nat.prime_two)
  let J := FixedBy.intermediateField K E tau
  have hj : J ≠ ⊤ := by
    intro h
    have hm : U ∈ J := by rw [h]; exact IntermediateField.mem_top
    exact hmove hm
  have hjbot : J = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top J).resolve_right hj
  refine ⟨htwo, fun y => ?_⟩
  change y ∈ J ↔ y ∈ Set.range (algebraMap K E)
  rw [hjbot,IntermediateField.mem_bot]

/-- Adjoining U to the field generated by the actual invariant coordinates
recovers V and x by the manuscript's inverse rational functions. -/
theorem invariant_coordinates_recover_euler
    {L : Type u} [Field L] [Algebra L E] [CharZero E]
    (xi : L) (x U : E) (k : ℕ)
    (hxi : xi ≠ 0) (hu : U ≠ 0) (hu1 : U ≠ 1)
    (hgen : IntermediateField.adjoin L ({U,x} : Set E) = ⊤) :
    let V := eulerV (algebraMap L E xi) x U k
    let S := IntermediateField.adjoin L ({quotientZ U, quotientW U V k} : Set E)
    IntermediateField.adjoin S ({U} : Set E) = ⊤ := by
  let V := eulerV (algebraMap L E xi) x U k
  let S := IntermediateField.adjoin L ({quotientZ U,quotientW U V k} : Set E)
  let T := IntermediateField.adjoin S ({U} : Set E)
  change T = ⊤
  have hU : U ∈ T := IntermediateField.subset_adjoin S _ (by simp)
  -- IntermediateField.pow_mem in the pinned library uses integer powers.
  -- Use the generic submonoid closure lemma for natural powers instead.
  have hpow (j : ℕ) : U ^ j ∈ T := _root_.pow_mem hU j
  have hW : quotientW U V k ∈ S :=
    IntermediateField.subset_adjoin L _ (by simp)
  have hWT : quotientW U V k ∈ T :=
    IntermediateField.algebraMap_mem T (⟨quotientW U V k,hW⟩ : S)
  have hxiT : algebraMap L E xi ∈ T :=
    IntermediateField.algebraMap_mem T (algebraMap L S xi)
  have hV : quotientW U V k * U^(k+1)/(U-1) = V := by
    unfold quotientW
    field_simp [hu,sub_ne_zero.mpr hu1,pow_ne_zero _ hu]
  have hVT : V ∈ T := by
    rw [← hV]
    exact T.div_mem (T.mul_mem hWT (hpow (k+1)))
      (T.sub_mem hU T.one_mem)
  have hxiE : algebraMap L E xi ≠ 0 := by
    intro hz
    apply hxi
    apply (algebraMap L E).injective
    rw [hz, map_zero]
  have hx : (V+1+U^(2*k+1))/(2*algebraMap L E xi) = x := by
    dsimp [V,eulerV]
    field_simp [hxiE]
    <;> ring
  have hxT : x ∈ T := by
    rw [← hx]
    exact T.div_mem (T.add_mem (T.add_mem hVT T.one_mem)
      (hpow (2*k+1))) (T.mul_mem (T.natCast_mem 2) hxiT)
  apply (IntermediateField.restrictScalars_eq_top_iff (K := L)).mp
  apply top_unique
  rw [← hgen, IntermediateField.adjoin_le_iff]
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · exact hU
  · exact hxT


/-- Assemble the exact Euler formulas into the fixed-field identification.
The ambient E is required to be generated by the Euler coordinates; the
actual normalized function field and its involution must be constructed
before this theorem certifies the geometric quotient. -/
theorem euler_fixed_field_of_generators
    {L : Type u} [Field L] [Algebra L E] [CharZero E]
    (xi : L) (x U : E) (k : ℕ) (tau : E ≃ₐ[L] E)
    (hxi : xi ≠ 0) (hx : x ≠ 0) (hu : U ≠ 0)
    (hm : U⁻¹ ≠ U)
    (he : (algebraMap L E xi)*x^2-(1+U^(2*k+1))*x+U^(2*k+1)=0)
    (hU : tau U = U⁻¹)
    (hX : tau x = ((algebraMap L E xi)*x)⁻¹)
    (hgen : IntermediateField.adjoin L ({U,x} : Set E) = ⊤) :
    let V := eulerV (algebraMap L E xi) x U k
    let S := IntermediateField.adjoin L ({quotientZ U,quotientW U V k} : Set E)
    Module.finrank S E = 2 ∧
      (∀ y : E, tau y = y ↔ y ∈ S) ∧
      (quotientW U V k)^2 =
        (quotientZ U-2)*((PaperIIClean.Module26.D E (2*k+1)).eval (quotientZ U)+
          2-4*algebraMap L E xi) := by
  let V := eulerV (algebraMap L E xi) x U k
  let Z := quotientZ U
  let W := quotientW U V k
  let S := IntermediateField.adjoin L ({Z,W} : Set E)
  change Module.finrank S E = 2 ∧ (∀ y : E, tau y = y ↔ y ∈ S) ∧
    W^2 = (Z-2)*((PaperIIClean.Module26.D E (2*k+1)).eval Z+2-4*algebraMap L E xi)
  have hxiE : algebraMap L E xi ≠ 0 := by
    intro hz
    apply hxi
    apply (algebraMap L E).injective
    rw [hz,map_zero]
  have hu1 : U ≠ 1 := by
    intro h
    apply hm
    simp [h]
  have hv : tau V = -V/U^(2*k+1) := by
    calc
      tau V = eulerV (algebraMap L E xi) ((algebraMap L E xi)*x)⁻¹ U⁻¹ k := by
        dsimp [V,eulerV]
        simp only [map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,
          hU,hX,tau.commutes]
      _ = -V/U^(2*k+1) :=
        euler_involution_discriminant _ x U k hx hu hxiE he
  have hz : tau Z = Z := quotient_z_invariant tau.toRingEquiv U hU
  have hw : tau W = W := quotient_w_invariant tau.toRingEquiv U V k hu hU hv
  let J := FixedBy.intermediateField L E tau
  have hSJ : S ≤ J := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hz
    · exact hw
  let tauS : E ≃ₐ[S] E :=
    { tau.toRingEquiv with
      commutes' := fun s => hSJ s.property }
  have hzS : Z ∈ S := IntermediateField.subset_adjoin L _ (by simp)
  let zS : S := ⟨Z,hzS⟩
  let p : Polynomial S := X^2-C zS*X+1
  have hp : p.Monic := by
    dsimp [p]
    monicity <;> norm_num
  have hd : p.natDegree = 2 := by
    dsimp [p]
    compute_degree <;> norm_num
  have hr : aeval U p = 0 := by
    dsimp [p,zS,Z,quotientZ]
    simp only [map_add,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C]
    change U^2-(U+U⁻¹)*U+1=0
    field_simp [hu]
    <;> ring
  have hg : IntermediateField.adjoin S ({U} : Set E) = ⊤ :=
    invariant_coordinates_recover_euler xi x U k hxi hu hu1 hgen
  have hfixed := quadratic_generator_fixed_field tauS U p hp hd hr hg
    (show tauS U ≠ U by change tau U ≠ U; rw [hU]; exact hm)
  refine ⟨hfixed.1,fun y => ?_,dickson_quotient_equation _ U V k hu (euler_discriminant _ x U k he)⟩
  change tauS y = y ↔ y ∈ S
  rw [hfixed.2 y]
  constructor
  · rintro ⟨s,rfl⟩
    exact s.property
  · intro hy
    exact ⟨⟨y,hy⟩,rfl⟩

end
end PaperIIExternal.DicksonQuotient
#print axioms PaperIIExternal.DicksonQuotient.eulerV
#print axioms PaperIIExternal.DicksonQuotient.quotientZ
#print axioms PaperIIExternal.DicksonQuotient.quotientW
#print axioms PaperIIExternal.DicksonQuotient.euler_discriminant
#print axioms PaperIIExternal.DicksonQuotient.euler_involution_discriminant
#print axioms PaperIIExternal.DicksonQuotient.quotient_z_invariant
#print axioms PaperIIExternal.DicksonQuotient.quotient_w_invariant
#print axioms PaperIIExternal.DicksonQuotient.dickson_quotient_equation
#print axioms PaperIIExternal.DicksonQuotient.quadratic_generator_fixed_field
#print axioms PaperIIExternal.DicksonQuotient.invariant_coordinates_recover_euler

#print axioms PaperIIExternal.DicksonQuotient.euler_fixed_field_of_generators
