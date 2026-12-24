import ActualDicksonGenusCech

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.TwoAffineCech
open scoped BigOperators
namespace PaperIIExternal.TwoChart
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

def edge : CechCochains.OrdIndex (I := Cover.{u}) 1 :=
  ⟨fun i => ULift.up i, fun _ _ h => h⟩

theorem unique_edge (i : CechCochains.OrdIndex (I := Cover.{u}) 1) :
    i = edge := by
  have h : (i.val 0).down < (i.val 1).down := i.property (by decide : (0 : Fin 2) < 1)
  have h0 : (i.val 0).down = (0 : Fin 2) := by omega
  have h1 : (i.val 1).down = (1 : Fin 2) := by omega
  apply Subtype.ext
  funext j
  apply ULift.ext
  change (i.val j).down = j
  fin_cases j
  · exact h0
  · exact h1

variable {L : Type u} [Field L] {X : Scheme.{u}} (f : X ⟶ Spec (.of L))
variable (U : Cover.{u} → X.Opens)
private abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

local notation "F" => structureModule X
local notation "C" => Stacks.Cech.alternatingCechModuleComplex f U (F)
local notation "T" => CechCochains.inter U edge.val
local notation "D" => cechD f U (F)

def readEdge (b : (C).X 1) : Γ(X,T) := b.val edge.val

theorem readEdge_bijective : Function.Bijective (readEdge f U) := by
  constructor
  · intro b c h
    apply (Stacks.Cech.piLinear_bijective f U (F) 1).1
    funext i
    have hi := unique_edge i
    subst i
    exact h
  · intro x
    let t : CechCochains.OrdCochain U (F).presheaf 1 := fun i => by
      have hi := unique_edge i
      subst i
      exact x
    obtain ⟨b, hb⟩ := (Stacks.Cech.piLinear_bijective f U (F) 1).2 t
    exact ⟨b, congrFun hb edge⟩

def restrictSection {V W : X.Opens} (h : W ≤ V) (x : Γ(X,V)) : Γ(X,W) :=
  X.presheaf.map (homOfLE h).op x

private theorem restrict_refl (W : X.Opens) (x : Γ(X,W)) :
    restrictSection (X := X) (le_refl W) x = x := by
  unfold restrictSection
  have h : (homOfLE (le_refl W)).op = 𝟙 (op W) := Subsingleton.elim _ _
  rw [h]
  exact congrArg (fun m : X.presheaf.obj (op W) ⟶ X.presheaf.obj (op W) => m x)
    (X.presheaf.map_id (op W))

theorem restrict_eq_bijective {V W : X.Opens} (h : W = V) :
    Function.Bijective (restrictSection (X := X) h.le) := by
  subst V
  have e : restrictSection (X := X) (le_refl W) = id := by
    funext x
    exact restrict_refl W x
  rw [e]
  exact Function.bijective_id

def face (j : Fin 2) : Fin 1 → Cover.{u} := edge.val ∘ j.succAbove
local notation "V" => CechCochains.inter U (face 1)
local notation "W" => CechCochains.inter U (face 0)

theorem read_boundary (a : (C).X 0) :
    readEdge f U ((D) a) =
      restrictSection (X := X) (CechCochains.inter_le_omit U edge.val 0) (a.val (face 0)) -
      restrictSection (X := X) (CechCochains.inter_le_omit U edge.val 1) (a.val (face 1)) := by
  unfold cechD
  rw [Stacks.Cech.alternatingCechModuleComplex_d f U (F) 0]
  change (CechCochains.cechD U (F).presheaf 0 a.val) edge.val = _
  -- Expose the degree-zero differential at its actual two-element index type.
  -- This follows Stacks.TwoAffineCech.cechD_sectionAlt at the pinned revision.
  change (∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) •
    CechCochains.restr (F).presheaf (CechCochains.inter_le_omit U edge.val j)
      (a.val (face j))) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_smul, sub_eq_add_neg] <;> rfl

theorem prescribe_faces (x : Γ(X,V)) (y : Γ(X,W)) :
    ∃ a : (C).X 0, a.val (face 1) = x ∧ a.val (face 0) = y := by
  classical
  let t : CechCochains.Cochain U (F).presheaf 0 :=
    Function.update (Function.update (fun _ => 0) (face 1) x) (face 0) y
  have ht : CechCochains.IsAlternating U (F).presheaf t := by
    constructor
    · intro i h
      exact (h (fun a b _ => Subsingleton.elim (α := Fin 1) a b)).elim
    · intro i a b h
      exact (h (Subsingleton.elim (α := Fin 1) a b)).elim
  have ne : (face 1 : Fin 1 → Cover.{u}) ≠ face 0 := by
    intro h
    have he := congrArg (fun k : Fin 1 → Cover.{u} => (k 0).down) h
    exact absurd he (by decide : (0 : Fin 2) ≠ 1)
  refine ⟨⟨t,ht⟩, ?_, ?_⟩
  · change t (face 1) = x
    simp only [t, Function.update_of_ne ne, Function.update_self]
  · change t (face 0) = y
    simp only [t, Function.update_self]

theorem boundary_iff (b : (C).X 1) {A B O : X.Opens}
    (hA : A = V) (hB : B = W) (hO : O = T) (ha : O ≤ A) (hb : O ≤ B) :
    b ∈ LinearMap.range (D) ↔
      ∃ (x : Γ(X,A)) (y : Γ(X,B)),
        restrictSection (X := X) ha x + restrictSection (X := X) hb y =
          restrictSection (X := X) hO.le (readEdge f U b) := by
  subst A
  subst B
  subst O
  have hid (v : Γ(X,T)) : restrictSection (X := X) (le_refl (T)) v = v := by
    exact restrict_refl (T) v
  rw [hid]
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨-a.val (face 1),a.val (face 0),?_⟩
    calc
      _ = restrictSection (X := X) hb (a.val (face 0)) -
          restrictSection (X := X) ha (a.val (face 1)) := by
            simp only [restrictSection, map_neg, sub_eq_add_neg, add_comm]
      _ = _ := (read_boundary f U a).symm
  · rintro ⟨x,y,h⟩
    obtain ⟨a,hx,hy⟩ := prescribe_faces f U (-x) y
    refine ⟨a,(readEdge_bijective f U).1 ?_⟩
    calc
      _ = restrictSection (X := X) hb (a.val (face 0)) -
          restrictSection (X := X) ha (a.val (face 1)) := read_boundary f U a
      _ = restrictSection (X := X) ha x + restrictSection (X := X) hb y := by
        simp only [hx, hy, restrictSection, map_neg, sub_neg_eq_add, add_comm]
      _ = _ := h

end
end PaperIIExternal.TwoChart

#print axioms PaperIIExternal.TwoChart.edge
#print axioms PaperIIExternal.TwoChart.unique_edge
#print axioms PaperIIExternal.TwoChart.readEdge
#print axioms PaperIIExternal.TwoChart.readEdge_bijective
#print axioms PaperIIExternal.TwoChart.restrictSection
#print axioms PaperIIExternal.TwoChart.restrict_eq_bijective
#print axioms PaperIIExternal.TwoChart.face
#print axioms PaperIIExternal.TwoChart.read_boundary
#print axioms PaperIIExternal.TwoChart.prescribe_faces
#print axioms PaperIIExternal.TwoChart.boundary_iff
