import PaperIIClean.CanonicalRaynaudAssembly

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open PaperIIClean.Manuscript.ToricFactor.Focus34
open PaperIIClean.Manuscript.RaynaudNaturality
open scoped TensorProduct

namespace PaperIIClean.Manuscript.RaynaudPeriod.Focus36
noncomputable section
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 200000

section Roots
variable (M : Type*) [Field M] [CharZero M] [IsAlgClosed M]
variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Include the trivial level n=0 in the verified compatible primitive
root tower, so it is indexed exactly like Module88.TateGroup. -/
def torusRoot : ℕ → M
  | 0 => 1
  | n+1 => (compatiblePrimitiveRoots M p n).val

theorem torusRoot_primitive (n : ℕ) : IsPrimitiveRoot (torusRoot M p n) (p^n) := by
  cases n with
  | zero => simp [torusRoot, IsPrimitiveRoot.one_right_iff]
  | succ n => exact (compatiblePrimitiveRoots M p n).property

theorem torusRoot_transition (n : ℕ) :
    torusRoot M p (n+1)^p = torusRoot M p n := by
  cases n with
  | zero => simpa [torusRoot] using (compatiblePrimitiveRoots M p 0).property.pow_eq_one
  | succ n => exact compatiblePrimitiveRoots_transition M p n

def torusUnitRoot (n : ℕ) : Mˣ :=
  ((torusRoot_primitive M p n).isUnit (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)).unit

theorem torusUnitRoot_primitive (n : ℕ) :
    IsPrimitiveRoot (torusUnitRoot M p n) (p^n) :=
  IsPrimitiveRoot.isUnit_unit (pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero) (torusRoot_primitive M p n)

theorem torusUnitRoot_transition (n : ℕ) :
    torusUnitRoot M p (n+1)^p = torusUnitRoot M p n := by
  apply Units.ext
  simpa [torusUnitRoot, IsUnit.unit_spec] using torusRoot_transition M p n

local instance levelNeZero (n : ℕ) : NeZero (p^n) :=
  ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩

/-- Identify the finite cyclic powers with the actual torsion subgroup
of the additive notation for the unit group. -/
def unitRootLevel (n : ℕ) :
    ZMod (p^n) ≃+ Module56.torsion (Additive Mˣ) (p^n) := by
  let h := torusUnitRoot_primitive M p n
  let e := h.zmodEquivZPowers
  let C := Subgroup.zpowers (torusUnitRoot M p n)
  have hc : C = rootsOfUnity (p^n) M := h.zpowers_eq
  let f : Additive C ≃+ Module56.torsion (Additive Mˣ) (p^n) :=
    { toFun := fun x => ⟨Additive.ofMul x.toMul.val, by
        change x.toMul.val ^ (p^n) = 1
        exact (mem_rootsOfUnity _ _).mp (hc ▸ x.toMul.property)⟩
      invFun := fun x => Additive.ofMul ⟨x.val.toMul, by
        rw [hc]
        exact (mem_rootsOfUnity _ _).mpr x.property⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl
      map_add' := fun x y => by apply Subtype.ext; rfl }
  exact e.trans f

theorem unitRootLevel_nat (n k : ℕ) :
    ((unitRootLevel M p n (k : ZMod (p^n))).val).toMul =
      torusUnitRoot M p n ^ k := by
  change ((torusUnitRoot_primitive M p n).zmodEquivZPowers
    (k : ZMod (p^n))).toMul.val = _
  rw [IsPrimitiveRoot.zmodEquivZPowers_apply_coe_nat]
  rfl

theorem unitRootLevel_transition (n : ℕ) (z : ZMod (p^(n+1))) :
    Module88.torsionTransition (Additive Mˣ) p n (unitRootLevel M p (n+1) z) =
      unitRootLevel M p n (ZMod.cast z) := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (k : ZMod (p^(n+1))) = z :=
    ⟨z.val,ZMod.natCast_zmod_val z⟩
  rw [← hk, ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ n))]
  apply Subtype.ext
  change ((unitRootLevel M p (n+1) (k : ZMod (p^(n+1)))).val).toMul ^ p =
    ((unitRootLevel M p n (k : ZMod (p^n))).val).toMul
  rw [unitRootLevel_nat, unitRootLevel_nat, ← pow_mul, Nat.mul_comm k p,
    pow_mul, torusUnitRoot_transition]

end Roots

section LimitCoordinates
variable {A : Type*} [AddCommGroup A]
variable (p : ℕ) [Fact (Nat.Prime p)] {d : ℕ}
variable (e : ∀ n, Module56.torsion A (p^n) ≃+ (Fin d → ZMod (p^n)))
variable (he : ∀ n x i, e n (Module88.torsionTransition A p n x) i =
    ZMod.cast (e (n+1) x i))

/-- Same inverse-limit construction as the verified period-lattice
coordinates, now with finite torsion coordinates. -/
def torsionCoordinateResidues (x : Module88.TateGroup A p) (i : Fin d) :
    padicResidueLimit p :=
  ⟨fun n => e n (x.val n) i,
    padicResidues_compatible_of_succ p _ (by
      intro n
      have h := he n (x.val (n+1)) i
      rw [x.property n] at h
      exact h.symm)⟩

def tateOfCoordinates (z : Fin d → ℤ_[p]) : Module88.TateGroup A p :=
  ⟨fun n => (e n).symm (fun i => PadicInt.toZModPow n (z i)), by
    intro n
    apply (e n).injective
    funext i
    rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n) (z i)⟩

def tateCoordinateEquiv : Module88.TateGroup A p ≃+ (Fin d → ℤ_[p]) where
  toFun x i := padicLimitLift p (torsionCoordinateResidues p e he x i)
  invFun := tateOfCoordinates p e he
  left_inv x := by
    apply Subtype.ext
    funext n
    apply (e n).injective
    change e n ((e n).symm
      (fun i => PadicInt.toZModPow n
        (padicLimitLift p (torsionCoordinateResidues p e he x i)))) =
      e n (x.val n)
    rw [AddEquiv.apply_symm_apply]
    funext i
    exact padicLimitLift_eval p (torsionCoordinateResidues p e he x i) n
  right_inv z := by
    funext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change PadicInt.toZModPow n
      (padicLimitLift p (torsionCoordinateResidues p e he (tateOfCoordinates p e he z) i)) =
        PadicInt.toZModPow n (z i)
    rw [padicLimitLift_eval]
    change e n ((e n).symm (fun j => PadicInt.toZModPow n (z j))) i = _
    rw [AddEquiv.apply_symm_apply]
  map_add' x y := by
    funext i
    change padicLimitLift p (torsionCoordinateResidues p e he (x+y) i) =
      padicLimitLift p (torsionCoordinateResidues p e he x i) +
      padicLimitLift p (torsionCoordinateResidues p e he y i)
    rw [← map_add]
    apply congrArg (padicLimitLift p)
    apply Subtype.ext
    funext n
    exact congrFun (map_add (e n) (x.val n) (y.val n)) i

theorem tateCoordinateEquiv_reduce (x : Module88.TateGroup A p) (n : ℕ) (i : Fin d) :
    PadicInt.toZModPow n (tateCoordinateEquiv p e he x i) = e n (x.val n) i :=
  padicLimitLift_eval p (torsionCoordinateResidues p e he x i) n

def canonicalTateCoordinates :
    letI := canonicalTateModule p A
    Module88.TateGroup A p ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) := by
  letI := canonicalTateModule p A
  refine { tateCoordinateEquiv p e he with map_smul' := ?_ }
  intro r x
  funext i
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  change PadicInt.toZModPow n (tateCoordinateEquiv p e he (r • x) i) =
    PadicInt.toZModPow n (r * tateCoordinateEquiv p e he x i)
  rw [map_mul, tateCoordinateEquiv_reduce, tateCoordinateEquiv_reduce]
  letI : Module (ZMod (p^n)) (Module56.torsion A (p^n)) :=
    AddCommGroup.zmodModule (by intro y; apply Subtype.ext; exact y.property)
  change e n (r.toZModPow n • x.val n) i = _
  exact congrFun (ZMod.map_smul (e n) (r.toZModPow n) (x.val n)) i

def rationalTateCoordinates :
    letI := canonicalTateModule p A
    (ℚ_[p] ⊗[ℤ_[p]] Module88.TateGroup A p) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p]) := by
  letI := canonicalTateModule p A
  exact ((canonicalTateCoordinates p e he).baseChange ℤ_[p] ℚ_[p] _ _).trans
    (((Pi.basisFun ℤ_[p] (Fin d)).baseChange ℚ_[p]).equivFun)

end LimitCoordinates

section Geometric
variable {L M : Type} [Field L] [Field M] [Algebra L M]
  [CharZero M] [IsAlgClosed M]
variable (p : ℕ) [Fact (Nat.Prime p)]
variable (T : GroupOverRing L) (d : ℕ)

/-- Actual split torus point coordinates: evaluate the natural
isomorphism at Spec M and use GammaSpecIso, not a supplied abstract
Tate-module equivalence. -/
def splitTorusPointCoordinates (hT : splitCoordinates d T) :
    GeometricPoints (M := M) T ≃+ (Fin d → Additive Mˣ) := by
  let e := Classical.choose hT
  let S := PointSource (K := L) (M := M)
  let c := Units.mapEquiv (CategoryTheory.Iso.commRingCatIsoToRingEquiv
    (Scheme.ΓSpecIso (CommRingCat.of M))).toMulEquiv
  exact {
    toFun := fun x i => Additive.ofMul (c (e S x.toMul i))
    invFun := fun z => Additive.ofMul ((e S).symm (fun i => c.symm (z i).toMul))
    left_inv := by intro x; simp
    right_inv := by intro z; funext i; simp
    map_add' := by intro x y; funext i; change Additive.ofMul (c (e S (x.toMul * y.toMul) i)) = _; simp [map_mul] }

def splitTorusFiniteCoordinates (hT : splitCoordinates d T) (n : ℕ) :
    Module56.torsion (GeometricPoints (M := M) T) (p^n) ≃+ (Fin d → ZMod (p^n)) := by
  let c := splitTorusPointCoordinates (M := M) T d hT
  let f := unitRootLevel M p n
  exact {
    toFun := fun x i => f.symm ⟨c x.val i, by
      have h := congrFun (congrArg c x.property) i
      change p^n • c x.val i = 0
      simpa only [map_nsmul, map_zero, Pi.smul_apply, Pi.zero_apply] using h⟩
    invFun := fun z => ⟨c.symm (fun i => (f (z i)).val), by
      apply c.injective
      rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply]
      funext i
      exact (f (z i)).property⟩
    left_inv := by
      intro x
      apply Subtype.ext
      apply c.injective
      rw [AddEquiv.apply_symm_apply]
      funext i
      exact congrArg Subtype.val (f.apply_symm_apply _)
    right_inv := by
      intro z
      funext i
      apply f.injective
      rw [AddEquiv.apply_symm_apply]
      apply Subtype.ext
      exact congrFun (c.apply_symm_apply _) i
    map_add' := by
      intro x y
      funext i
      change f.symm _ = f.symm _ + f.symm _
      apply f.injective
      simp only [AddEquiv.apply_symm_apply, map_add]
      apply Subtype.ext
      exact congrFun (map_add c x.val y.val) i }

theorem splitTorusFiniteCoordinates_transition (hT : splitCoordinates d T)
    (n : ℕ) (x : Module56.torsion (GeometricPoints (M := M) T) (p^(n+1))) (i : Fin d) :
    splitTorusFiniteCoordinates p T d hT n
        (Module88.torsionTransition (GeometricPoints (M := M) T) p n x) i =
      ZMod.cast (splitTorusFiniteCoordinates p T d hT (n+1) x i) := by
  let c := splitTorusPointCoordinates (M := M) T d hT
  let z := splitTorusFiniteCoordinates p T d hT (n+1) x i
  apply (unitRootLevel M p n).injective
  rw [← unitRootLevel_transition]
  change unitRootLevel M p n ((unitRootLevel M p n).symm _) =
    Module88.torsionTransition (Additive Mˣ) p n (unitRootLevel M p (n+1) z)
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  change c (p • x.val) i = p • (unitRootLevel M p (n+1) z).val
  have hz : (unitRootLevel M p (n+1) z).val = c x.val i :=
    congrArg Subtype.val ((unitRootLevel M p (n+1)).apply_symm_apply _)
  rw [hz, map_nsmul]
  rfl

/-- Construct the missing rank equivalence from the actual point
functor and coherent primitive roots. -/
def actualSplitTorusRank (hT : splitCoordinates d T) :
    letI := canonicalTateModule p (GeometricPoints (M := M) T)
    (ℚ_[p] ⊗[ℤ_[p]] Module88.TateGroup (GeometricPoints (M := M) T) p) ≃ₗ[ℚ_[p]]
      (Fin d → ℚ_[p]) :=
  rationalTateCoordinates p (splitTorusFiniteCoordinates p T d hT)
    (splitTorusFiniteCoordinates_transition p T d hT)

end Geometric
end
end PaperIIClean.Manuscript.RaynaudPeriod.Focus36
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.unitRootLevel_transition
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.canonicalTateCoordinates
#print axioms PaperIIClean.Manuscript.RaynaudPeriod.Focus36.actualSplitTorusRank
