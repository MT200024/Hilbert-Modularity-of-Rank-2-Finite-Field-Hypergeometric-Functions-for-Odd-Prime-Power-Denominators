import PaperIIClean.CyclotomicDescent
import PaperIIClean.ResidualInvolution
import PaperIIClean.RaynaudDescent
import PaperIIClean.EulerResidualTrace
import PaperIIClean.CyclotomicCentreBounds
import Mathlib.Tactic

/-!
Paper II, authoritative manuscript of 2026-11-24.
Labels: lem:ratio-field, prop:direct-residual, lem:B-det,
lem:promotion, prop:terminal-strict-audit.

This file proves the global cyclotomic field identity using actual
intermediate fields, and combines the earlier residual involution and
normal eigenspace lemmas. The local ramification theorem, construction of
geometric Galois representations, Chebotarev/Brauer--Nesbitt and the
geometric polarization are not supplied by this file.
-/

namespace PaperIIClean.Module15

open scoped BigOperators

section Cyclotomic

variable {L : Type*} [Field L]

/-- A primitive root of order greater than two differs from its inverse. -/
theorem primitive_ne_inverse {p : ℕ} {w : L} (hw : IsPrimitiveRoot w p)
    (hp : 2 < p) : w ≠ w⁻¹ := by
  intro he
  have hw0 : w ≠ 0 := hw.ne_zero (by omega)
  have hsq : w^2 = 1 := by
    calc
      w^2 = w*w := pow_two w
      _ = w*w⁻¹ := congrArg (fun x : L => w*x) he
      _ = 1 := mul_inv_cancel₀ hw0
  exact (hw.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) hp) hsq

/-- The indicated power of a primitive prime-power root has exact order p.
The exponent b is a-1 in the manuscript. -/
theorem prime_root_from_power (p b : ℕ) (hp : 2 < p) {z : L}
    (hz : IsPrimitiveRoot z (p^(b+1))) : IsPrimitiveRoot (z^(p^b)) p := by
  have hb : p^b ≠ 0 := ne_of_gt (pow_pos (by omega : 0 < p) b)
  have hd : p^b ∣ p^(b+1) := ⟨p, pow_succ p b⟩
  have he : p^(b+1) / p^b = p := by
    rw [pow_succ]
    exact Nat.mul_div_right p (Nat.pos_of_ne_zero hb)
  simpa only [he] using hz.pow_of_dvd hb hd

variable [Algebra ℚ L]

/-- Adjoining an element moved by inversion to the real cyclotomic
subfield generates the full cyclotomic field. -/
theorem ratio_field_adjoin {N : ℕ} [NeZero N]
    [IsCyclotomicExtension {N} ℚ L] {z w : L}
    (hz : IsPrimitiveRoot z N) (c : L ≃ₐ[ℚ] L)
    (hc : c z = z⁻¹) (hw : c w ≠ w) :
    IntermediateField.adjoin ℚ ({z+z⁻¹, w} : Set L) = ⊤ := by
  classical
  let : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {N} ℚ L
  let : IsGalois ℚ L := IsCyclotomicExtension.isGalois {N} ℚ L
  let A : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({z+z⁻¹,w} : Set L)
  change A = ⊤
  have hs : z+z⁻¹ ∈ A := IntermediateField.mem_adjoin_of_mem ℚ (by simp)
  have hwmem : w ∈ A := IntermediateField.mem_adjoin_of_mem ℚ (by simp)
  have hf : ∀ σ ∈ A.fixingSubgroup, σ = 1 := by
    intro σ hσ
    have hfix := (IntermediateField.mem_fixingSubgroup_iff A σ).mp hσ
    rcases (Module4.fixes_symmetric_sum_iff hz c hc σ).mp (hfix _ hs) with h | h
    · exact h
    · have hcw := hfix w hwmem
      rw [h] at hcw
      exact False.elim (hw hcw)
  apply top_unique
  intro x _
  have hx : x ∈ IntermediateField.fixedField A.fixingSubgroup := by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ hσ
    rw [hf σ hσ]
    rfl
  rwa [IsGalois.fixedField_fixingSubgroup A] at hx

/-- Global field identity K_(p^(b+1))(zeta_p)=F_(p^(b+1)), using
actual generators and the cyclotomic automorphism, not degree hypotheses. -/
theorem prime_power_ratio_field (p b : ℕ) (hp : 2 < p)
    [NeZero (p^(b+1))] [IsCyclotomicExtension {p^(b+1)} ℚ L] :
    IntermediateField.adjoin ℚ
      ({IsCyclotomicExtension.zeta (p^(b+1)) ℚ L +
        (IsCyclotomicExtension.zeta (p^(b+1)) ℚ L)⁻¹,
        (IsCyclotomicExtension.zeta (p^(b+1)) ℚ L)^(p^b)} : Set L) = ⊤ := by
  let z := IsCyclotomicExtension.zeta (p^(b+1)) ℚ L
  have hz : IsPrimitiveRoot z (p^(b+1)) := IsCyclotomicExtension.zeta_spec _ _ _
  let cz := Step11.cyclotomicInversion (p^(b+1)) L
  have hc : cz z = z⁻¹ := IsCyclotomicExtension.fromZetaAut_spec _ _
  change IntermediateField.adjoin ℚ ({z+z⁻¹, z^(p^b)} : Set L) = ⊤
  apply ratio_field_adjoin hz cz hc
  rw [Module4.inversion_map_pow cz hc]
  exact Ne.symm (primitive_ne_inverse (prime_root_from_power p b hp hz) hp)

/-- The inversion automorphism detects the primitive pth root. -/
theorem ratio_inversion_detects_prime {p : ℕ} {w : L}
    (hw : IsPrimitiveRoot w p) (hp : 2 < p)
    (c : L ≃ₐ[ℚ] L) (hc : c w = w⁻¹) : c w ≠ w := by
  rw [hc]
  exact Ne.symm (primitive_ne_inverse hw hp)

end Cyclotomic

section SimpleConstituents

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- A simple representation with a nonzero H-fixed vector is trivial on H
when H is normal. Simplicity is the actual invariant-submodule condition. -/
theorem simple_constituent_trivial_on_normal (rho : G → V →ₗ[k] V)
    (H : Subgroup G) (hmul : ∀ g h v, rho (g*h) v = rho g (rho h v))
    (hn : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (hirr : ∀ S : Submodule k V, (∀ g v, v ∈ S → rho g v ∈ S) →
      S = ⊥ ∨ S = ⊤)
    (hex : ∃ v : V, v ≠ 0 ∧ ∀ h ∈ H, rho h v = v) :
    ∀ h ∈ H, ∀ v, rho h v = v := by
  let S := Module13.characterSubspace rho (H : Set G) (fun _ => (1 : k))
  have hstable : ∀ g v, v ∈ S → rho g v ∈ S := by
    intro g v hv
    have hh : v ∈ Module13.characterSubspace rho (H : Set G) (1 : G →* k) := hv
    exact Module13.normal_characterSubspace_stable rho H (1 : G →* k) hmul hn g v hh
  obtain ⟨v, hv, hfix⟩ := hex
  have hvS : v ∈ S := by
    change ∀ h ∈ H, rho h v = (1 : k) • v
    simpa only [one_smul] using hfix
  have hne : S ≠ ⊥ := by
    intro he
    rw [he, Submodule.mem_bot] at hvS
    exact hv hvS
  have htop : S = ⊤ := (hirr S hstable).resolve_left hne
  intro h hh x
  have hx : x ∈ S := by rw [htop]; exact Submodule.mem_top
  change (∀ g ∈ H, rho g x = (1 : k) • x) at hx
  simpa only [one_smul] using hx h hh

end SimpleConstituents

section QuadraticAction

variable {k G : Type*} [Field k] [Group G]

/-- A character with values in {1,-1} has square one. -/
theorem sign_character_square (delta : G →* k)
    (h : ∀ g, delta g = 1 ∨ delta g = -1) (g : G) : delta g*delta g = 1 := by
  rcases h g with he | he
  · rw [he, one_mul]
  · rw [he]; ring

/-- A sign character is unchanged by inversion of its values. -/
theorem sign_character_self_inverse (delta : G →* k)
    (h : ∀ g, delta g = 1 ∨ delta g = -1) (g : G) :
    (delta g)⁻¹ = delta g :=
  Module8.quadratic_self_inverse _ (sign_character_square delta h g)

/-- The determinant-one and sign characters exchange under twisting. -/
theorem sign_character_twist (delta : G →* k)
    (h : ∀ g, delta g = 1 ∨ delta g = -1) :
    ∀ g, (delta g*1, delta g*delta g) = (delta g, 1) := by
  intro g
  exact Module8.quadratic_twist_swap _ (sign_character_square delta h g)

variable {V : Type*} [MulAction G V]

/-- The action of a representative of the negative coset squares to one. -/
theorem negative_coset_involution (delta : G →* k) (s : G)
    (hs : delta s = -1) (hk : ∀ g, delta g = 1 → ∀ v : V, g • v = v)
    (v : V) : s • (s • v) = v := by
  rw [← mul_smul]
  apply hk
  rw [map_mul, hs]
  ring

/-- Any two negative-coset elements have identical actions if the kernel
of the sign character acts trivially. -/
theorem negative_coset_action (delta : G →* k) (s g : G)
    (hs : delta s = -1) (hg : delta g = -1)
    (hk : ∀ h, delta h = 1 → ∀ v : V, h • v = v) (v : V) : g • v = s • v := by
  have hsg : s • (g • v) = v := by
    rw [← mul_smul]
    apply hk
    rw [map_mul, hs, hg]
    ring
  calc
    g • v = s • (s • (g • v)) := (negative_coset_involution delta s hs hk _).symm
    _ = s • v := by rw [hsg]

end QuadraticAction

section CoordinateBasis

variable {k : Type*} [Field k]

/-- The linear map taking the standard coordinate basis to v and w. -/
def basisMap (v w : k × k) : (k × k) →ₗ[k] (k × k) where
  toFun x := (x.1*v.1+x.2*w.1, x.1*v.2+x.2*w.2)
  map_add' x y := by
    apply Prod.ext
    · change (x.1+y.1)*v.1+(x.2+y.2)*w.1 =
        (x.1*v.1+x.2*w.1)+(y.1*v.1+y.2*w.1)
      ring
    · change (x.1+y.1)*v.2+(x.2+y.2)*w.2 =
        (x.1*v.2+x.2*w.2)+(y.1*v.2+y.2*w.2)
      ring
  map_smul' r x := by
    apply Prod.ext
    · change (r*x.1)*v.1+(r*x.2)*w.1 = r*(x.1*v.1+x.2*w.1)
      ring
    · change (r*x.1)*v.2+(r*x.2)*w.2 = r*(x.1*v.2+x.2*w.2)
      ring

/-- Nonzero column determinant gives injectivity of the basis map. -/
theorem basisMap_injective (v w : k × k) (h : Module8.columnDet v w ≠ 0) :
    Function.Injective (basisMap v w) := by
  intro x y he
  have hn : v.1*w.2-v.2*w.1 ≠ 0 := h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change x.1*v.1+x.2*w.1 = y.1*v.1+y.2*w.1 at h1
  change x.1*v.2+x.2*w.2 = y.1*v.2+y.2*w.2 at h2
  apply Prod.ext
  · have hz : (x.1-y.1)*(v.1*w.2-v.2*w.1) = 0 := by
      linear_combination w.2*h1-w.1*h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)
  · have hz : (x.2-y.2)*(v.1*w.2-v.2*w.1) = 0 := by
      linear_combination v.1*h2-v.2*h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)

/-- The spanning calculation from Module 8 gives surjectivity. -/
theorem basisMap_surjective (v w : k × k) (h : Module8.columnDet v w ≠ 0) :
    Function.Surjective (basisMap v w) := by
  intro z
  obtain ⟨r,s,he⟩ := Module8.eigenbasis_spans v w z h
  exact ⟨(r,s),he⟩

/-- A genuine linear equivalence associated to the two independent columns. -/
noncomputable def basisEquiv (v w : k × k) (h : Module8.columnDet v w ≠ 0) :
    (k × k) ≃ₗ[k] (k × k) :=
  LinearEquiv.ofBijective (basisMap v w) ⟨basisMap_injective v w h, basisMap_surjective v w h⟩

end CoordinateBasis

section ResidualBasis

variable {k G : Type*} [Field k] [Group G] [MulAction G (k × k)]

/-- An actual common eigenbasis for the action factoring through the
sign character, given the matrix of a negative-coset representative. -/
theorem residual_sign_eigenbasis (delta : G →* k)
    (hd : ∀ g, delta g = 1 ∨ delta g = -1)
    (hk : ∀ g, delta g = 1 → ∀ v : k × k, g • v = v)
    (s : G) (hs : delta s = -1) (h2 : (2 : k) ≠ 0)
    (a b c d : k) (ha : ∀ v : k × k, s • v = Module8.action a b c d v)
    (hdet : a*d-b*c = -1) :
    ∃ v w : k × k, Module8.columnDet v w ≠ 0 ∧
      (∀ g : G, g • v = v) ∧
      (∀ g : G, g • w = (delta g*w.1, delta g*w.2)) := by
  have hsq : ∀ v : k × k, Module8.action a b c d (Module8.action a b c d v) = v := by
    intro v
    simpa only [ha] using negative_coset_involution delta s hs hk v
  have h11 : a*a+b*c = 1 := by
    have he := congrArg Prod.fst (hsq (1,0))
    simpa [Module8.action] using he
  have h22 : c*b+d*d = 1 := by
    have he := congrArg Prod.snd (hsq (0,1))
    simpa [Module8.action] using he
  obtain ⟨v,w,hv,hw,hvw⟩ := Module8.involution_eigenbasis_coordinates a b c d h2 h11 h22 hdet
  refine ⟨v,w,hvw,?_,?_⟩
  · intro g
    rcases hd g with he | he
    · exact hk g he v
    · rw [negative_coset_action delta s g hs he hk, ha, hv]
  · intro g
    rcases hd g with he | he
    · simp only [hk g he w, he, one_mul]
    · simp only [negative_coset_action delta s g hs he hk w, ha, hw, he, neg_one_mul]

/-- Explicit equivariant linear isomorphism with the trivial and sign
characters, after establishing trivial action of the character kernel. -/
theorem residual_sign_equivalence (delta : G →* k)
    (hd : ∀ g, delta g = 1 ∨ delta g = -1)
    (hk : ∀ g, delta g = 1 → ∀ v : k × k, g • v = v)
    (s : G) (hs : delta s = -1) (h2 : (2 : k) ≠ 0)
    (a b c d : k) (ha : ∀ v : k × k, s • v = Module8.action a b c d v)
    (hdet : a*d-b*c = -1) :
    ∃ e : (k × k) ≃ₗ[k] (k × k), ∀ (g : G) (x : k × k),
      g • e x = e (x.1, delta g*x.2) := by
  obtain ⟨v,w,hvw,hv,hw⟩ := residual_sign_eigenbasis delta hd hk s hs h2 a b c d ha hdet
  have hv' : Module8.action a b c d v = v := (ha v).symm.trans (hv s)
  have hw' : Module8.action a b c d w = (-w.1,-w.2) := by
    have he := hw s
    rw [ha, hs] at he
    simpa only [neg_one_mul] using he
  have hv1 := congrArg Prod.fst hv'
  have hv2 := congrArg Prod.snd hv'
  have hw1 := congrArg Prod.fst hw'
  have hw2 := congrArg Prod.snd hw'
  change a*v.1+b*v.2 = v.1 at hv1
  change c*v.1+d*v.2 = v.2 at hv2
  change a*w.1+b*w.2 = -w.1 at hw1
  change c*w.1+d*w.2 = -w.2 at hw2
  refine ⟨basisEquiv v w hvw, ?_⟩
  intro g x
  change g • basisMap v w x = basisMap v w (x.1, delta g*x.2)
  rcases hd g with he | he
  · rw [hk g he, he, one_mul]
  · rw [negative_coset_action delta s g hs he hk, ha, he]
    apply Prod.ext
    · change a*(x.1*v.1+x.2*w.1)+b*(x.1*v.2+x.2*w.2) =
        x.1*v.1+((-1)*x.2)*w.1
      linear_combination x.1*hv1+x.2*hw1
    · change c*(x.1*v.1+x.2*w.1)+d*(x.1*v.2+x.2*w.2) =
        x.1*v.2+((-1)*x.2)*w.2
      linear_combination x.1*hv2+x.2*hw2

end ResidualBasis

section Pairing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Distinct eigenspaces of a self-adjoint operator are orthogonal. -/
theorem selfadjoint_eigenspaces_orthogonal (B : V →ₗ[k] V →ₗ[k] k)
    (T : V →ₗ[k] V) (hself : ∀ x y, B (T x) y = B x (T y))
    (x y : V) (a b : k) (ha : T x = a • x) (hb : T y = b • y)
    (hne : a ≠ b) : B x y = 0 := by
  have he := hself x y
  rw [ha, hb] at he
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at he
  have hz : (a-b)*B x y = 0 := by linear_combination he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

/-- Nondegeneracy restricts to each eigenspace if the whole vector space
is spanned by a finite family of distinct eigenspaces. -/
theorem eigenspace_pairing_nondegenerate {I : Type*} [Fintype I]
    (B : V →ₗ[k] V →ₗ[k] k) (T : V →ₗ[k] V)
    (hself : ∀ x y, B (T x) y = B x (T y))
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (S : I → Submodule k V) (e : I → k) (he : Function.Injective e)
    (hEig : ∀ i x, x ∈ S i → T x = e i • x)
    (hspan : ∀ y : V, ∃ v : I → V, (∀ i, v i ∈ S i) ∧ (∑ i, v i) = y)
    (i : I) (x : V) (hx : x ∈ S i)
    (hz : ∀ y ∈ S i, B x y = 0) : x = 0 := by
  classical
  apply hnd x
  intro y
  obtain ⟨v,hv,hy⟩ := hspan y
  rw [← hy, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : i = j
  · subst j
    exact hz (v i) (hv i)
  · exact selfadjoint_eigenspaces_orthogonal B T hself x (v j) (e i) (e j)
      (hEig i x hx) (hEig j (v j) (hv j)) (fun h => hj (he h))

end Pairing

section Determinant

variable {k : Type*} [Field k]

/-- The standard alternating form on two coordinates scales by the determinant. -/
theorem alternating_form_transform (a b c d : k) (x y : k × k) :
    Module8.columnDet (Module8.action a b c d x) (Module8.action a b c d y) =
      (a*d-b*c)*Module8.columnDet x y := by
  simp only [Module8.columnDet, Module8.action]
  ring

/-- A nondegenerate alternating form with multiplier epsilon gives the
rank-two determinant formula, once a pair of nonzero pairing is chosen. -/
theorem determinant_from_pairing_multiplier (a b c d eps : k)
    (x y : k × k) (hn : Module8.columnDet x y ≠ 0)
    (h : Module8.columnDet (Module8.action a b c d x) (Module8.action a b c d y) =
      eps*Module8.columnDet x y) : a*d-b*c = eps := by
  apply mul_right_cancel₀ hn
  rw [← alternating_form_transform, h]

/-- A quadratic twist leaves the determinant of a rank-two action unchanged. -/
theorem quadratic_twist_determinant (a b c d t : k) (ht : t*t = 1) :
    (t*a)*(t*d)-(t*b)*(t*c) = a*d-b*c := by
  calc
    _ = (t*t)*(a*d-b*c) := by ring
    _ = _ := by rw [ht, one_mul]

/-- The dual action has inverse determinant, given the inverse matrix entries. -/
theorem dual_determinant (a b c d : k) (h : a*d-b*c ≠ 0) :
    (d/(a*d-b*c))*(a/(a*d-b*c))-
      (-c/(a*d-b*c))*(-b/(a*d-b*c)) = (a*d-b*c)⁻¹ := by
  calc
    _ = (a*d-b*c)*((a*d-b*c)⁻¹)^2 := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      calc
        _ = ((a*d-b*c)*(a*d-b*c)⁻¹)*(a*d-b*c)⁻¹ := by ring
        _ = _ := by rw [mul_inv_cancel₀ h, one_mul]

end Determinant

section Promotion

variable {E F F' : Type*} [Field E] [Field F] [Field F']

/-- Equality of Frobenius polynomials after an injective field embedding
already implies equality over the common coefficient field. -/
theorem coefficient_polynomial_descent (f : E →+* F) (P Q : Polynomial E)
    (h : P.map f = Q.map f) : P = Q := by
  apply Polynomial.ext
  intro n
  apply f.injective
  simpa only [Polynomial.coeff_map] using congrArg (fun R : Polynomial F => R.coeff n) h

/-- Transport equality of Frobenius polynomials to any other coefficient field. -/
theorem coefficient_polynomial_transport (f : E →+* F) (g : E →+* F')
    (P Q : Polynomial E) (h : P.map f = Q.map f) : P.map g = Q.map g := by
  rw [coefficient_polynomial_descent f P Q h]

/-- Simultaneous transport at all good primes, using common coefficients. -/
theorem compatible_polynomial_transport {I : Type*} (good : Set I)
    (P Q : I → Polynomial E) (f : E →+* F) (g : E →+* F')
    (h : ∀ i ∈ good, (P i).map f = (Q i).map f) :
    ∀ i ∈ good, (P i).map g = (Q i).map g := by
  intro i hi
  exact coefficient_polynomial_transport f g (P i) (Q i) (h i hi)

end Promotion

section EulerPolynomial

variable {F k : Type*} [Field F] [Fintype F] [Field k]
variable {p : ℕ} [Fact (Nat.Prime p)] [CharP k p]

/-- Combine the Euler character sum calculation with the residual
quadratic polynomial, with the determinant supplied by the pairing. -/
theorem euler_residual_polynomial (A : F → k) (t : F) (a : ℕ)
    (ht : t ≠ 0) (ht1 : t ≠ 1) (hzero : A 0 = 0)
    (hpow : ∀ y : F, y ≠ 0 → A y ^ (p^a) = 1)
    (hd : p ∣ Fintype.card F - 1) (d : k) (hdet : d = 1) :
    (Polynomial.X : Polynomial k)^2 -
      Polynomial.C (Module7.reducedEulerSum A t) * Polynomial.X +
      Polynomial.C d = (Polynomial.X - 1)^2 := by
  exact Module8.residual_polynomial _ d
    (Module7.reducedEulerSum_eq_two (p := p) A t a ht ht1 hzero hpow hd) hdet

end EulerPolynomial

section DepthAudit

/-- The numerical implication in the strict-depth proposition for p >= 5.
Apply separately to either cusp depth, not to both simultaneously. -/
theorem terminal_strict_audit (p a k e s : ℚ) (he : 0 < e)
    (hp : 5 ≤ p) (hk : 2*a+1 ≤ k) (hs : 2*s = k-(2*a-e)) :
    s = (k-2*a+e)/2 ∧ 2/(p-1) < s := by
  have hf := Module9.twin_depth_formula a k e s hs
  refine ⟨hf, ?_⟩
  rw [hf]
  exact (Module9.deep_cusp_bound p a k e hp hk he).1

/-- The numerical implication at the ternary threshold. -/
theorem terminal_strict_audit_ternary (a k e s : ℚ) (he : 0 < e)
    (hk : 2*a+2 ≤ k) (hs : 2*s = k-(2*a-e)) :
    s = (k-2*a+e)/2 ∧ 1 < s := by
  have hf := Module9.twin_depth_formula a k e s hs
  refine ⟨hf, ?_⟩
  rw [hf]
  exact (Module9.ternary_deep_cusp_bound a k e hk he).1

end DepthAudit

end PaperIIClean.Module15

#print axioms PaperIIClean.Module15.primitive_ne_inverse
#print axioms PaperIIClean.Module15.prime_root_from_power
#print axioms PaperIIClean.Module15.ratio_field_adjoin
#print axioms PaperIIClean.Module15.prime_power_ratio_field
#print axioms PaperIIClean.Module15.ratio_inversion_detects_prime
#print axioms PaperIIClean.Module15.simple_constituent_trivial_on_normal
#print axioms PaperIIClean.Module15.sign_character_square
#print axioms PaperIIClean.Module15.sign_character_self_inverse
#print axioms PaperIIClean.Module15.sign_character_twist
#print axioms PaperIIClean.Module15.negative_coset_involution
#print axioms PaperIIClean.Module15.negative_coset_action
#print axioms PaperIIClean.Module15.basisMap
#print axioms PaperIIClean.Module15.basisMap_injective
#print axioms PaperIIClean.Module15.basisMap_surjective
#print axioms PaperIIClean.Module15.basisEquiv
#print axioms PaperIIClean.Module15.residual_sign_eigenbasis
#print axioms PaperIIClean.Module15.residual_sign_equivalence
#print axioms PaperIIClean.Module15.selfadjoint_eigenspaces_orthogonal
#print axioms PaperIIClean.Module15.eigenspace_pairing_nondegenerate
#print axioms PaperIIClean.Module15.alternating_form_transform
#print axioms PaperIIClean.Module15.determinant_from_pairing_multiplier
#print axioms PaperIIClean.Module15.quadratic_twist_determinant
#print axioms PaperIIClean.Module15.dual_determinant
#print axioms PaperIIClean.Module15.coefficient_polynomial_descent
#print axioms PaperIIClean.Module15.coefficient_polynomial_transport
#print axioms PaperIIClean.Module15.compatible_polynomial_transport
#print axioms PaperIIClean.Module15.euler_residual_polynomial
#print axioms PaperIIClean.Module15.terminal_strict_audit
#print axioms PaperIIClean.Module15.terminal_strict_audit_ternary

/-! Modules 61--62: residual ordering and the ratio as actual unit
characters. These statements isolate the order-independent sign and
its restriction to decomposition groups in prop:SWcheck.
The construction of the residual representation and the arithmetic
identification of the sign with cyclotomic restriction are separate. -/
namespace PaperIIClean.Module62
variable {G k : Type*} [Group G] [Field k]

def ratio (chi1 chi2 : G →* kˣ) : G →* kˣ where
  toFun g := chi1 g * (chi2 g)⁻¹
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul,mul_inv_rev]
    ac_rfl

/-- Both possible residual orders have the same ratio when the
characters are the trivial character and a quadratic character. -/
theorem ratio_either_order (chi1 chi2 delta : G →* kˣ)
    (hs : ∀ g, delta g * delta g = 1)
    (h : (chi1 = 1 ∧ chi2 = delta) ∨ (chi1 = delta ∧ chi2 = 1)) :
    ratio chi1 chi2 = delta ∧ ratio chi2 chi1 = delta := by
  have hi : ∀ g, (delta g)⁻¹ = delta g := by
    intro g
    calc
      (delta g)⁻¹ = (delta g)⁻¹ * (delta g * delta g) := by rw [hs,mul_one]
      _ = delta g := by group
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    constructor <;> ext g <;> simp [ratio,hi]

theorem ratio_kernel_of_either_order (chi1 chi2 delta : G →* kˣ)
    (hs : ∀ g, delta g * delta g = 1)
    (h : (chi1 = 1 ∧ chi2 = delta) ∨ (chi1 = delta ∧ chi2 = 1)) :
    (ratio chi1 chi2).ker = delta.ker ∧ (ratio chi2 chi1).ker = delta.ker := by
  obtain ⟨h1,h2⟩ := ratio_either_order chi1 chi2 delta hs h
  rw [h1,h2]
  exact ⟨rfl,rfl⟩

/-- The same residual order satisfies the oddness and decomposition
group nontriviality checks, once the cyclotomic sign has those values.
This does not establish the field cut out by that sign. -/
theorem ratio_local_and_odd (chi1 chi2 delta : G →* kˣ)
    (hs : ∀ g, delta g * delta g = 1)
    (h : (chi1 = 1 ∧ chi2 = delta) ∨ (chi1 = delta ∧ chi2 = 1))
    (c : G) (hc : delta c = -1)
    (D : Subgroup G) (d : D) (hd : delta d ≠ 1) :
    ratio chi1 chi2 c = -1 ∧ ratio chi2 chi1 c = -1 ∧
      (ratio chi1 chi2).comp D.subtype ≠ 1 ∧
      (ratio chi2 chi1).comp D.subtype ≠ 1 := by
  obtain ⟨h1,h2⟩ := ratio_either_order chi1 chi2 delta hs h
  rw [h1,h2]
  have hn : delta.comp D.subtype ≠ 1 := by
    intro he
    apply hd
    have hv := congrArg (fun f : D →* kˣ => f d) he
    simpa using hv
  exact ⟨hc,hc,hn,hn⟩

end PaperIIClean.Module62
#print axioms PaperIIClean.Module62.ratio
#print axioms PaperIIClean.Module62.ratio_either_order
#print axioms PaperIIClean.Module62.ratio_kernel_of_either_order
#print axioms PaperIIClean.Module62.ratio_local_and_odd

/-! Manuscript lem:ratio-field: the exact global ratio field and the
nontrivial action of the real-subfield fixing group on the p-th root
of unity. The action has exactly the two values corresponding to +1
and -1. Surjectivity of absolute and local Galois restriction to this
finite quotient is a separate arithmetic obligation. -/
namespace PaperIIClean.Manuscript.RatioField
noncomputable section
variable (p b : ℕ) (F : Type*) [Field F] [Algebra ℚ F]
variable [NeZero (p^(b+1))] [IsCyclotomicExtension {p^(b+1)} ℚ F]
local notation "z" => IsCyclotomicExtension.zeta (p^(b+1)) ℚ F
local notation "u" => (z^(p^b))
local notation "A" => IntermediateField.adjoin ℚ ({z+z⁻¹} : Set F)

/-- The actual fixing subgroup of the real cyclotomic field acts
on the primitive p-th root with precisely the two distinct values. -/
theorem ratio_field_and_two_values (hp : 2 < p) :
    IntermediateField.adjoin ℚ ({z+z⁻¹,u} : Set F) = ⊤ ∧
    IsPrimitiveRoot u p ∧ u ≠ u⁻¹ ∧
    (∀ σ : F ≃ₐ[ℚ] F, σ ∈ (A).fixingSubgroup →
      σ u = u ∨ σ u = u⁻¹) ∧
    (∃ σ : F ≃ₐ[ℚ] F, σ ∈ (A).fixingSubgroup ∧ σ u = u⁻¹) := by
  have hz := IsCyclotomicExtension.zeta_spec (p^(b+1)) ℚ F
  let c := Step11.cyclotomicInversion (p^(b+1)) F
  have hc : c z = z⁻¹ := IsCyclotomicExtension.fromZetaAut_spec _ _
  have hu : IsPrimitiveRoot u p := Module15.prime_root_from_power p b hp hz
  have hcu : c u = u⁻¹ := Module4.inversion_map_pow c hc (p^b)
  have hzmem : z+z⁻¹ ∈ A :=
    IntermediateField.mem_adjoin_of_mem ℚ (Set.mem_singleton_iff.mpr rfl)
  refine ⟨Module15.prime_power_ratio_field p b hp,hu,
    Module15.primitive_ne_inverse hu hp,?_,?_⟩
  · intro σ hσ
    have hfix := (IntermediateField.mem_fixingSubgroup_iff A σ).mp hσ _ hzmem
    rcases (Module4.fixes_symmetric_sum_iff hz c hc σ).mp hfix with h | h
    · left
      rw [h]
      rfl
    · right
      rw [h]
      exact hcu
  · refine ⟨c,?_,hcu⟩
    rw [← Step11.fixedField_of_inversion hz c hc]
    exact (IntermediateField.mem_fixingSubgroup_iff _ c).mpr
      (fun y hy => (IntermediateField.mem_fixedField_iff _ _).mp hy c ⟨1,by simp⟩)

end
end PaperIIClean.Manuscript.RatioField
#print axioms PaperIIClean.Manuscript.RatioField.ratio_field_and_two_values

/-! lem:B-det: the actual bilinear form on a two-dimensional
coefficient space determines the determinant. The geometric existence
and nondegeneracy of the restricted Weil pairing remain inputs. -/
namespace PaperIIClean.Manuscript.BDet
variable {k : Type*} [Field k]

theorem alternating_coordinate_formula
    (B : (k × k) →ₗ[k] (k × k) →ₗ[k] k)
    (ha : ∀ x, B x x = 0) (x y : k × k) :
    B x y = B (1,0) (0,1) * (x.1*y.2-x.2*y.1) := by
  let e : k × k := (1,0)
  let f : k × k := (0,1)
  have hsum := ha (e+f)
  simp only [map_add,LinearMap.add_apply,ha,zero_add,add_zero] at hsum
  have hskew : B f e = -B e f := by linear_combination hsum
  have hx : x = x.1 • e + x.2 • f := by ext <;> simp [e,f]
  have hy : y = y.1 • e + y.2 • f := by ext <;> simp [e,f]
  calc
    B x y = B (x.1 • e + x.2 • f) (y.1 • e + y.2 • f) :=
      congrArg₂ (fun a b => B a b) hx hy
    _ = B e f * (x.1*y.2-x.2*y.1) := by
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,ha,hskew]
      ring
    _ = _ := rfl

theorem determinant_of_alternating_pairing
    (B : (k × k) →ₗ[k] (k × k) →ₗ[k] k)
    (ha : ∀ x, B x x = 0)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (a b c d eps : k)
    (h : ∀ x y, B (Module8.action a b c d x) (Module8.action a b c d y) = eps * B x y) :
    a*d-b*c = eps := by
  have hn : B (1,0) (0,1) ≠ 0 := by
    intro hz
    have hzero : ((1,0) : k × k) = 0 := hnd (1,0) (fun y => by
      rw [alternating_coordinate_formula B ha,hz,zero_mul])
    have h1 := congrArg Prod.fst hzero
    exact one_ne_zero h1
  have he := h (1,0) (0,1)
  rw [alternating_coordinate_formula B ha (Module8.action a b c d (1,0))
    (Module8.action a b c d (0,1))] at he
  have he' : B (1,0) (0,1) * (a*d-b*c) = B (1,0) (0,1) * eps := by
    simpa [Module8.action,mul_comm eps,mul_comm c b] using he
  exact mul_left_cancel₀ hn he'

theorem determinant_dual_and_odd
    (B : (k × k) →ₗ[k] (k × k) →ₗ[k] k)
    (ha : ∀ x, B x x = 0)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (a b c d eps : k) (heps : eps ≠ 0)
    (h : ∀ x y, B (Module8.action a b c d x) (Module8.action a b c d y) = eps * B x y) :
    a*d-b*c = eps ∧
    (d/(a*d-b*c))*(a/(a*d-b*c))-(-c/(a*d-b*c))*(-b/(a*d-b*c)) = eps⁻¹ ∧
    (eps = -1 → a*d-b*c = -1 ∧ eps⁻¹ = -1) := by
  have hd := determinant_of_alternating_pairing B ha hnd a b c d eps h
  refine ⟨hd,?_,?_⟩
  · have hne : a*d-b*c ≠ 0 := hd ▸ heps
    rw [Module15.dual_determinant a b c d hne,hd]
  · intro hh
    rw [hd,hh]
    simp

end PaperIIClean.Manuscript.BDet
#print axioms PaperIIClean.Manuscript.BDet.alternating_coordinate_formula
#print axioms PaperIIClean.Manuscript.BDet.determinant_dual_and_odd

/-! Lemma #23: derive self-adjointness of the symmetric deck
correspondence from invariance of a bilinear pairing. The pairing
on the actual Tate module and rational polarization remain geometric
obligations, rather than assumptions concealed in a definition. -/
namespace PaperIIClean.Manuscript.BDet
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem deck_symmetric_selfadjoint
    (B : V →ₗ[K] V →ₗ[K] K) (s : V ≃ₗ[K] V)
    (hs : ∀ x y, B (s x) (s y) = B x y) (x y : V) :
    B (s x+s.symm x) y = B x (s y+s.symm y) := by
  have h1 := hs x (s.symm y)
  rw [s.apply_symm_apply] at h1
  have h2 := hs (s.symm x) y
  rw [s.apply_symm_apply] at h2
  simp only [map_add,LinearMap.add_apply]
  rw [h1,← h2,add_comm]

theorem primitive_projector_pairing_nondegenerate
    (B : V →ₗ[K] V →ₗ[K] K)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (e : Module.End K V) (he : e*e = e)
    (hself : ∀ x y, B (e x) y = B x (e y))
    (x : V) (hx : x ∈ e.range)
    (hz : ∀ y ∈ e.range, B x y = 0) : x = 0 := by
  have hfix : e x = x := by
    obtain ⟨v,rfl⟩ := hx
    exact congrArg (fun f : Module.End K V => f v) he
  apply hnd x
  intro y
  calc
    B x y = B (e x) y := by rw [hfix]
    _ = B x (e y) := hself x y
    _ = 0 := hz (e y) ⟨y,rfl⟩

end PaperIIClean.Manuscript.BDet
#print axioms PaperIIClean.Manuscript.BDet.deck_symmetric_selfadjoint
#print axioms PaperIIClean.Manuscript.BDet.primitive_projector_pairing_nondegenerate


/-! #23: transfer self-adjointness from the symmetric deck action to
the quotient pairing, using the degree-two scaling of pullback.
The geometric polarization and degree-two pairing identity still
have to be instantiated on the actual Jacobians. -/
namespace PaperIIClean.Manuscript.BDet
variable {K V Z : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

theorem quotient_symmetric_selfadjoint
    (B : V →ₗ[K] V →ₗ[K] K) (BZ : Z →ₗ[K] Z →ₗ[K] K)
    (s : V ≃ₗ[K] V) (hs : ∀ x y, B (s x) (s y) = B x y)
    (pull : Z →ₗ[K] V) (T : Z →ₗ[K] Z)
    (hT : ∀ x, pull (T x) = s (pull x)+s.symm (pull x))
    (hscale : ∀ x y, B (pull x) (pull y) = 2 * BZ x y) (x y : Z) :
    BZ (T x) y = BZ x (T y) := by
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  calc
    2 * BZ (T x) y = B (pull (T x)) (pull y) := (hscale (T x) y).symm
    _ = B (s (pull x)+s.symm (pull x)) (pull y) := by rw [hT]
    _ = B (pull x) (s (pull y)+s.symm (pull y)) :=
      deck_symmetric_selfadjoint B s hs (pull x) (pull y)
    _ = B (pull x) (pull (T y)) := by rw [hT]
    _ = 2 * BZ x (T y) := hscale x (T y)

end PaperIIClean.Manuscript.BDet
#print axioms PaperIIClean.Manuscript.BDet.quotient_symmetric_selfadjoint


/-! #23: polynomial combinations of a self-adjoint endomorphism
remain self-adjoint; this is the finite linear-combination step
needed for the primitive rational idempotent. -/
namespace PaperIIClean.Manuscript.BDet
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem selfadjoint_endomorphism_pow
    (B : V →ₗ[K] V →ₗ[K] K) (T : Module.End K V)
    (hT : ∀ x y, B (T x) y = B x (T y)) (n : ℕ) (x y : V) :
    B ((T^n) x) y = B x ((T^n) y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply]
    rw [hT,ih]
    exact congrArg (fun f : Module.End K V => B x (f y))
      ((pow_succ T n).symm.trans (pow_succ' T n))

theorem selfadjoint_power_combination
    (B : V →ₗ[K] V →ₗ[K] K) (T : Module.End K V)
    (hT : ∀ x y, B (T x) y = B x (T y))
    (s : Finset ℕ) (c : ℕ → K) (x y : V) :
    B ((∑ n ∈ s, c n • T^n) x) y =
      B x ((∑ n ∈ s, c n • T^n) y) := by
  classical
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [selfadjoint_endomorphism_pow B T hT n x y]

end PaperIIClean.Manuscript.BDet
#print axioms PaperIIClean.Manuscript.BDet.selfadjoint_endomorphism_pow
#print axioms PaperIIClean.Manuscript.BDet.selfadjoint_power_combination
