import PaperIIClean.CyclotomicQuadraticCharacter
import Mathlib.Tactic

/-!
Paper II, manuscript 2026-11-24, prop:direct-residual and thm:intro-residual.
The rank-two residual descent is proved for linear operators over a field.
Trace and determinant on the normal subgroup are inputs; the Euler/Frobenius
comparison and its extension to all elements remain separate obligations.
Semisimplicity is expressed by the invariant-subspace complement property.
No geometric representation or Chebotarev theorem is introduced here.
-/

namespace PaperIIClean.Module18

section Coordinates
variable {k : Type*} [Field k]

/-- Trace in the standard coordinate basis. -/
def coordTrace (A : (k × k) →ₗ[k] (k × k)) : k :=
  (A (1,0)).1 + (A (0,1)).2

/-- Determinant in the standard coordinate basis. -/
def coordDet (A : (k × k) →ₗ[k] (k × k)) : k :=
  Module8.columnDet (A (1,0)) (A (0,1))

/-- A linear operator is determined by its two columns. -/
theorem linear_action_coordinates (A : (k × k) →ₗ[k] (k × k)) (x : k × k) :
    A x = Module8.action (A (1,0)).1 (A (0,1)).1
      (A (1,0)).2 (A (0,1)).2 x := by
  have hx : x = x.1 • ((1,0) : k × k) + x.2 • ((0,1) : k × k) := by
    apply Prod.ext
    · change x.1 = x.1*1+x.2*0
      ring
    · change x.2 = x.1*0+x.2*1
      ring
  calc
    A x = A (x.1 • ((1,0) : k × k) + x.2 • ((0,1) : k × k)) := congrArg A hx
    _ = x.1 • A (1,0) + x.2 • A (0,1) := by rw [map_add, map_smul, map_smul]
    _ = _ := by
      apply Prod.ext
      · change x.1*(A (1,0)).1+x.2*(A (0,1)).1 =
          (A (1,0)).1*x.1+(A (0,1)).1*x.2
        ring
      · change x.1*(A (1,0)).2+x.2*(A (0,1)).2 =
          (A (1,0)).2*x.1+(A (0,1)).2*x.2
        ring

/-- The trace of a composition in coordinates. -/
theorem coordTrace_comp (A B : (k × k) →ₗ[k] (k × k)) :
    coordTrace (A.comp B) =
      (A (1,0)).1*(B (1,0)).1+(A (0,1)).1*(B (1,0)).2+
      (A (1,0)).2*(B (0,1)).1+(A (0,1)).2*(B (0,1)).2 := by
  change (A (B (1,0))).1 + (A (B (0,1))).2 = _
  rw [linear_action_coordinates A (B (1,0)), linear_action_coordinates A (B (0,1))]
  simp only [Module8.action]
  ring

/-- Trace two determines the bottom-right entry. -/
theorem trace_two_bottom (A : (k × k) →ₗ[k] (k × k)) (ht : coordTrace A = 2) :
    (A (0,1)).2 = 1-((A (1,0)).1-1) := by
  unfold coordTrace at ht
  linear_combination ht

/-- The trace and determinant of a unipotent matrix imply the nilpotent equation. -/
theorem unipotent_centered (A : (k × k) →ₗ[k] (k × k))
    (ht : coordTrace A = 2) (hd : coordDet A = 1) :
    ((A (1,0)).1-1)^2+(A (0,1)).1*(A (1,0)).2 = 0 := by
  unfold coordTrace at ht
  unfold coordDet Module8.columnDet at hd
  linear_combination (A (1,0)).1*ht-hd

/-- The trace of the product imposes the mixed nilpotent equation. -/
theorem unipotent_mixed (A B : (k × k) →ₗ[k] (k × k))
    (ha : coordTrace A = 2) (hb : coordTrace B = 2)
    (hab : coordTrace (A.comp B) = 2) :
    2*((A (1,0)).1-1)*((B (1,0)).1-1)+
      (A (0,1)).1*(B (1,0)).2+(A (1,0)).2*(B (0,1)).1 = 0 := by
  have he := coordTrace_comp A B
  rw [hab, trace_two_bottom A ha, trace_two_bottom B hb] at he
  linear_combination -he

/-- A nonzero upper-right entry yields a common fixed column for two unipotents. -/
theorem unipotent_pair_b (u b c v e f : k) (hb : b ≠ 0)
    (ha : u^2+b*c = 0) (hd : v^2+e*f = 0)
    (hm : 2*u*v+b*f+c*e = 0) : v*b-e*u = 0 ∧ f*b+v*u = 0 := by
  have hsq : (v*b-e*u)^2 = 0 := by
    linear_combination b^2*hd+e^2*ha-b*e*hm
  have hfirst : v*b-e*u = 0 := by
    have hprod : (v*b-e*u)*(v*b-e*u) = 0 := by simpa only [pow_two] using hsq
    exact (mul_eq_zero.mp hprod).elim id id
  have hsecond : b*(f*b+v*u) = 0 := by
    linear_combination b*hm-u*hfirst-e*ha
  exact ⟨hfirst, (mul_eq_zero.mp hsecond).resolve_left hb⟩

/-- A nonzero lower-left entry gives the other coordinate chart. -/
theorem unipotent_pair_c (u b c v e f : k) (hc : c ≠ 0)
    (ha : u^2+b*c = 0) (hd : v^2+e*f = 0)
    (hm : 2*u*v+b*f+c*e = 0) : v*u+e*c = 0 ∧ f*u-v*c = 0 := by
  have ha' : (-u)^2+c*b = 0 := by linear_combination ha
  have hd' : (-v)^2+f*e = 0 := by linear_combination hd
  have hm' : 2*(-u)*(-v)+c*e+b*f = 0 := by linear_combination hm
  obtain ⟨h1,h2⟩ := unipotent_pair_b (-u) c b (-v) f e hc ha' hd' hm'
  exact ⟨by linear_combination h2, by linear_combination h1⟩

/-- Every family of such nilpotents has a nonzero simultaneous fixed vector. -/
theorem common_unipotent_vector {I : Type*} (u b c : I → k)
    (h : ∀ i, (u i)^2+b i*c i = 0)
    (hm : ∀ i j, 2*u i*u j+b i*c j+c i*b j = 0) :
    ∃ x : k × k, x ≠ 0 ∧ ∀ i,
      Module8.action (1+u i) (b i) (c i) (1-u i) x = x := by
  classical
  by_cases hb : ∃ i, b i ≠ 0
  · obtain ⟨i,hi⟩ := hb
    refine ⟨(b i,-u i), ?_, ?_⟩
    · intro he
      exact hi (congrArg Prod.fst he)
    · intro j
      obtain ⟨h1,h2⟩ := unipotent_pair_b (u i) (b i) (c i) (u j) (b j) (c j)
        hi (h i) (h j) (hm i j)
      apply Prod.ext
      · change (1+u j)*b i+b j*(-u i) = b i
        linear_combination h1
      · change c j*b i+(1-u j)*(-u i) = -u i
        linear_combination h2
  · by_cases hc : ∃ i, c i ≠ 0
    · obtain ⟨i,hi⟩ := hc
      refine ⟨(u i,c i), ?_, ?_⟩
      · intro he
        exact hi (congrArg Prod.snd he)
      · intro j
        obtain ⟨h1,h2⟩ := unipotent_pair_c (u i) (b i) (c i) (u j) (b j) (c j)
          hi (h i) (h j) (hm i j)
        apply Prod.ext
        · change (1+u j)*u i+b j*c i = u i
          linear_combination h1
        · change c j*u i+(1-u j)*c i = c i
          linear_combination h2
    · refine ⟨(1,0), ?_, ?_⟩
      · intro he
        exact one_ne_zero (congrArg Prod.fst he)
      · intro i
        have hb0 : b i = 0 := by by_contra hn; exact hb ⟨i,hn⟩
        have hc0 : c i = 0 := by by_contra hn; exact hc ⟨i,hn⟩
        have hu : (u i)^2 = 0 := by simpa only [hb0,hc0,zero_mul,add_zero] using h i
        have hup : u i*u i = 0 := by simpa only [pow_two] using hu
        have hu0 : u i = 0 := (mul_eq_zero.mp hup).elim id id
        rw [hb0,hc0,hu0]
        norm_num [Module8.action]

/-- The displacement of a vector under a trace-two operator fixing v is collinear with v. -/
theorem displacement_collinear (A : (k × k) →ₗ[k] (k × k))
    (ht : coordTrace A = 2) (v x : k × k) (hv : A v = v) :
    Module8.columnDet v (A x-x) = 0 := by
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  rw [linear_action_coordinates A v] at h1 h2
  change (A (1,0)).1*v.1+(A (0,1)).1*v.2 = v.1 at h1
  change (A (1,0)).2*v.1+(A (0,1)).2*v.2 = v.2 at h2
  rw [linear_action_coordinates A x]
  change v.1*((A (1,0)).2*x.1+(A (0,1)).2*x.2-x.2)-
    v.2*((A (1,0)).1*x.1+(A (0,1)).1*x.2-x.1) = 0
  unfold coordTrace at ht
  linear_combination x.1*h2-x.2*h1+(v.1*x.2-v.2*x.1)*ht

/-- Two collinear coordinate vectors, with the first nonzero, differ by a scalar. -/
theorem scalar_of_columnDet_zero (v y : k × k) (hv : v ≠ 0)
    (h : Module8.columnDet v y = 0) : ∃ t : k, y = t • v := by
  change v.1*y.2-v.2*y.1 = 0 at h
  by_cases hr : v.1 = 0
  · have hs : v.2 ≠ 0 := by
      intro hs
      apply hv
      exact Prod.ext hr hs
    refine ⟨y.2/v.2, ?_⟩
    apply Prod.ext
    · change y.1 = (y.2/v.2)*v.1
      have hz : v.2*y.1 = 0 := by simpa only [hr,zero_mul,zero_sub,neg_eq_zero] using h
      rw [hr,mul_zero]
      exact (mul_eq_zero.mp hz).resolve_left hs
    · change y.2 = (y.2/v.2)*v.2
      exact (div_mul_cancel₀ _ hs).symm
  · refine ⟨y.1/v.1, ?_⟩
    apply Prod.ext
    · change y.1 = (y.1/v.1)*v.1
      exact (div_mul_cancel₀ _ hr).symm
    · change y.2 = (y.1/v.1)*v.2
      apply mul_right_cancel₀ hr
      calc
        y.2*v.1 = y.1*v.2 := by linear_combination h
        _ = ((y.1/v.1)*v.1)*v.2 := by rw [div_mul_cancel₀ _ hr]
        _ = ((y.1/v.1)*v.2)*v.1 := by ring

end Coordinates

section NormalDescent
variable {k G : Type*} [Field k] [Group G]

/-- Existence of a simultaneous fixed vector for the actual linear operators on H. -/
theorem normal_subgroup_fixed_vector (rho : G → (k × k) →ₗ[k] (k × k))
    (H : Subgroup G) (hmul : ∀ g h x, rho (g*h) x = rho g (rho h x))
    (ht : ∀ g ∈ H, coordTrace (rho g) = 2)
    (hd : ∀ g ∈ H, coordDet (rho g) = 1) :
    ∃ v : k × k, v ≠ 0 ∧ ∀ g ∈ H, rho g v = v := by
  let u : H → k := fun g => (rho g.val (1,0)).1-1
  let b : H → k := fun g => (rho g.val (0,1)).1
  let c : H → k := fun g => (rho g.val (1,0)).2
  have hn : ∀ i, (u i)^2+b i*c i = 0 := by
    intro i
    exact unipotent_centered (rho i.val) (ht _ i.property) (hd _ i.property)
  have hc : ∀ i j, 2*u i*u j+b i*c j+c i*b j = 0 := by
    intro i j
    have he : (rho i.val).comp (rho j.val) = rho (i.val*j.val) := by
      apply LinearMap.ext
      intro x
      exact (hmul i.val j.val x).symm
    exact unipotent_mixed (rho i.val) (rho j.val) (ht _ i.property) (ht _ j.property)
      (by rw [he]; exact ht _ (H.mul_mem i.property j.property))
  obtain ⟨v,hv,hfix⟩ := common_unipotent_vector u b c hn hc
  refine ⟨v,hv,?_⟩
  intro g hg
  rw [linear_action_coordinates, trace_two_bottom (rho g) (ht g hg)]
  have he := hfix (⟨g,hg⟩ : H)
  change Module8.action (1+((rho g (1,0)).1-1)) (rho g (0,1)).1
    (rho g (1,0)).2 (1-((rho g (1,0)).1-1)) v = v at he
  have ha : 1+((rho g (1,0)).1-1) = (rho g (1,0)).1 := by ring
  rw [ha] at he
  exact he

/-- The fixed submodule of a normal subgroup is invariant under the whole group. -/
theorem normal_fixed_submodule_stable (rho : G → (k × k) →ₗ[k] (k × k))
    (H : Subgroup G) (hmul : ∀ g h x, rho (g*h) x = rho g (rho h x))
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (g : G) (x : k × k)
    (hx : x ∈ Module13.characterSubspace rho (H : Set G) (fun _ => (1 : k))) :
    rho g x ∈ Module13.characterSubspace rho (H : Set G) (fun _ => (1 : k)) :=
  Module13.normal_characterSubspace_stable rho H (1 : G →* k) hmul hnormal g x hx

/-- A displacement lies in the common fixed submodule, as soon as it has a nonzero vector. -/
theorem displacement_in_fixed_submodule (rho : G → (k × k) →ₗ[k] (k × k))
    (H : Subgroup G) (ht : ∀ g ∈ H, coordTrace (rho g) = 2)
    (v : k × k) (hv : v ≠ 0)
    (hfix : ∀ g ∈ H, rho g v = v) (g : G) (hg : g ∈ H) (x : k × k) :
    rho g x-x ∈ Module13.characterSubspace rho (H : Set G) (fun _ => (1 : k)) := by
  let S := Module13.characterSubspace rho (H : Set G) (fun _ => (1 : k))
  have hvS : v ∈ S := by
    change ∀ h ∈ H, rho h v = (1 : k) • v
    simpa only [one_smul] using hfix
  obtain ⟨t,he⟩ := scalar_of_columnDet_zero v (rho g x-x) hv
    (displacement_collinear (rho g) (ht g hg) v x (hfix g hg))
  change rho g x-x ∈ S
  rw [he]
  exact S.smul_mem t hvS

/-- Semisimplicity in invariant-complement form. This is a property of the
linear representation, not an axiom or a conclusion assumed about H. -/
def InvariantComplements (rho : G → (k × k) →ₗ[k] (k × k)) : Prop :=
  ∀ S : Submodule k (k × k), (∀ g x, x ∈ S → rho g x ∈ S) →
    ∃ T : Submodule k (k × k),
      (∀ g x, x ∈ T → rho g x ∈ T) ∧
      (∀ x : k × k, ∃ s ∈ S, ∃ t ∈ T, s+t = x) ∧
      (∀ x : k × k, x ∈ S → x ∈ T → x = 0)

/-- The normal subgroup acts trivially on a semisimple rank-two representation
whose subgroup elements all have trace 2 and determinant 1. -/
theorem semisimple_normal_trivial (rho : G → (k × k) →ₗ[k] (k × k))
    (H : Subgroup G) (hmul : ∀ g h x, rho (g*h) x = rho g (rho h x))
    (hnormal : ∀ g h : G, h ∈ H → g⁻¹*h*g ∈ H)
    (ht : ∀ g ∈ H, coordTrace (rho g) = 2)
    (hd : ∀ g ∈ H, coordDet (rho g) = 1)
    (hss : InvariantComplements rho) : ∀ g ∈ H, ∀ x, rho g x = x := by
  obtain ⟨v,hv,hfix⟩ := normal_subgroup_fixed_vector rho H hmul ht hd
  let S := Module13.characterSubspace rho (H : Set G) (fun _ => (1 : k))
  have hstable : ∀ g x, x ∈ S → rho g x ∈ S :=
    normal_fixed_submodule_stable rho H hmul hnormal
  obtain ⟨T,hT,hspan,hdisj⟩ := hss S hstable
  intro g hg x
  obtain ⟨s,hs,t,htmem,he⟩ := hspan x
  have hsfix : rho g s = s := by
    change (∀ h ∈ H, rho h s = (1 : k) • s) at hs
    simpa only [one_smul] using hs g hg
  have htfix : rho g t = t := by
    apply sub_eq_zero.mp
    apply hdisj
    · exact displacement_in_fixed_submodule rho H ht v hv hfix g hg t
    · exact T.sub_mem (hT g t htmem) htmem
  rw [← he,map_add,hsfix,htfix]

/-- The kernel of a scalar character is closed under conjugation. -/
theorem sign_kernel_normal (delta : G →* k) (g h : G) (hh : h ∈ delta.ker) :
    g⁻¹*h*g ∈ delta.ker := by
  change delta h = 1 at hh
  change delta (g⁻¹*h*g) = 1
  rw [Module13.character_conjugation,hh]

/-- In particular, the rank-two semisimple action is trivial on the kernel
of the residual sign character under the trace/determinant hypotheses. -/
theorem semisimple_sign_kernel_trivial (rho : G → (k × k) →ₗ[k] (k × k))
    (delta : G →* k) (hmul : ∀ g h x, rho (g*h) x = rho g (rho h x))
    (ht : ∀ g, delta g = 1 → coordTrace (rho g) = 2)
    (hd : ∀ g, delta g = 1 → coordDet (rho g) = 1)
    (hss : InvariantComplements rho) : ∀ g, delta g = 1 → ∀ x, rho g x = x := by
  exact semisimple_normal_trivial rho delta.ker hmul (sign_kernel_normal delta) ht hd hss

/-- The final algebraic residual descent: an actual equivariant linear
isomorphism with the trivial and sign characters. The trace condition is
on every element of the kernel, not just selected Frobenius elements. -/
theorem semisimple_sign_equivalence (rho : G → (k × k) →ₗ[k] (k × k))
    (delta : G →* k) (hone : ∀ x, rho 1 x = x)
    (hmul : ∀ g h x, rho (g*h) x = rho g (rho h x))
    (hvalues : ∀ g, delta g = 1 ∨ delta g = -1)
    (ht : ∀ g, delta g = 1 → coordTrace (rho g) = 2)
    (hd : ∀ g, coordDet (rho g) = delta g)
    (hss : InvariantComplements rho) (s : G) (hs : delta s = -1)
    (h2 : (2 : k) ≠ 0) :
    ∃ e : (k × k) ≃ₗ[k] (k × k), ∀ (g : G) (x : k × k),
      rho g (e x) = e (x.1,delta g*x.2) := by
  have hk : ∀ g, delta g = 1 → ∀ x, rho g x = x :=
    semisimple_sign_kernel_trivial rho delta hmul ht
      (fun g hg => (hd g).trans hg) hss
  let : MulAction G (k × k) :=
    { smul := fun g x => rho g x
      one_smul := hone
      mul_smul := hmul }
  have hdet : (rho s (1,0)).1*(rho s (0,1)).2-
      (rho s (0,1)).1*(rho s (1,0)).2 = -1 := by
    have he := (hd s).trans hs
    change (rho s (1,0)).1*(rho s (0,1)).2-
      (rho s (1,0)).2*(rho s (0,1)).1 = -1 at he
    rw [mul_comm (rho s (0,1)).1 (rho s (1,0)).2]
    exact he
  exact Module15.residual_sign_equivalence delta hvalues hk s hs h2
    (rho s (1,0)).1 (rho s (0,1)).1 (rho s (1,0)).2 (rho s (0,1)).2
    (linear_action_coordinates (rho s)) hdet

end NormalDescent

end PaperIIClean.Module18

#print axioms PaperIIClean.Module18.coordTrace
#print axioms PaperIIClean.Module18.coordDet
#print axioms PaperIIClean.Module18.linear_action_coordinates
#print axioms PaperIIClean.Module18.coordTrace_comp
#print axioms PaperIIClean.Module18.trace_two_bottom
#print axioms PaperIIClean.Module18.unipotent_centered
#print axioms PaperIIClean.Module18.unipotent_mixed
#print axioms PaperIIClean.Module18.unipotent_pair_b
#print axioms PaperIIClean.Module18.unipotent_pair_c
#print axioms PaperIIClean.Module18.common_unipotent_vector
#print axioms PaperIIClean.Module18.displacement_collinear
#print axioms PaperIIClean.Module18.scalar_of_columnDet_zero
#print axioms PaperIIClean.Module18.normal_subgroup_fixed_vector
#print axioms PaperIIClean.Module18.normal_fixed_submodule_stable
#print axioms PaperIIClean.Module18.displacement_in_fixed_submodule
#print axioms PaperIIClean.Module18.InvariantComplements
#print axioms PaperIIClean.Module18.semisimple_normal_trivial
#print axioms PaperIIClean.Module18.sign_kernel_normal
#print axioms PaperIIClean.Module18.semisimple_sign_kernel_trivial
#print axioms PaperIIClean.Module18.semisimple_sign_equivalence
