import Prop15CharacterProjector

/-! For a composite odd level, intersect the kernels at every prime
dividing the level. The proof applies once the geometric transfer and
the simultaneous deck labels are available on the same realization. -/
namespace PaperIIExternal.Prop15
noncomputable section
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {W : ℕ → Type*} [∀ p, AddCommGroup (W p)] [∀ p, Module K (W p)]

def primitiveSpace (N : ℕ) (q : ∀ p, V →ₗ[K] W p) : Submodule K V :=
  ⨅ p : ℕ, ⨅ (_ : Nat.Prime p), ⨅ (_ : p ∣ N), (q p).ker

theorem mem_primitiveSpace (N : ℕ) (q : ∀ p, V →ₗ[K] W p) (v : V) :
    v ∈ primitiveSpace N q ↔ ∀ p : ℕ, Nat.Prime p → p ∣ N → q p v = 0 := by
  simp only [primitiveSpace, Submodule.mem_iInf, LinearMap.mem_ker]

theorem primitiveSpace_on_character (N m : ℕ)
    (pull : ∀ p, W p →ₗ[K] V) (q : ∀ p, V →ₗ[K] W p)
    (deck : ℕ → ℕ → V →ₗ[K] V) (z : ℕ → K)
    (roots : ∀ p : ℕ, Nat.Prime p → p ∣ N → IsPrimitiveRoot (z p) p)
    (degree : ∀ p : ℕ, Nat.Prime p → p ∣ N → ∀ w, q p (pull p w) = (p : K) • w)
    (trace : ∀ p : ℕ, Nat.Prime p → p ∣ N → ∀ v,
      pull p (q p v) = ∑ j ∈ Finset.range p, deck p j v)
    (v : V) (hv : v ≠ 0)
    (label : ∀ p : ℕ, Nat.Prime p → p ∣ N → ∀ j,
      deck p j v = ((z p)^m)^j • v) :
    v ∈ primitiveSpace N q ↔ N.Coprime m := by
  have atPrime (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ N) :
      q p v = 0 ↔ ¬ p ∣ m := by
    have e := new_membership_iff hp.pos (roots p hp hd) (pull p) (q p) (deck p)
      (degree p hp hd) (trace p hp hd) m v hv (label p hp hd)
    rw [new_range_eq_kernel hp.pos (pull p) (q p) (degree p hp hd),
      LinearMap.mem_ker] at e
    exact e
  rw [mem_primitiveSpace]
  constructor
  · intro h
    exact Nat.coprime_of_dvd (fun p hp hd => (atPrime p hp hd).mp (h p hp hd))
  · intro h p hp hd
    apply (atPrime p hp hd).mpr
    intro hm
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hm h

theorem primitiveSpace_prime_power (p a : ℕ) (hp : p.Prime)
    (q : ∀ r, V →ₗ[K] W r) :
    primitiveSpace (p^(a+1)) q = (q p).ker := by
  ext v
  rw [mem_primitiveSpace, LinearMap.mem_ker]
  constructor
  · intro h
    exact h p hp ⟨p^a, by rw [pow_succ, mul_comm]⟩
  · intro h r hr hd
    have e : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)
    subst r
    exact h
end
end PaperIIExternal.Prop15

#print axioms PaperIIExternal.Prop15.primitiveSpace
#print axioms PaperIIExternal.Prop15.mem_primitiveSpace
#print axioms PaperIIExternal.Prop15.primitiveSpace_on_character
#print axioms PaperIIExternal.Prop15.primitiveSpace_prime_power
