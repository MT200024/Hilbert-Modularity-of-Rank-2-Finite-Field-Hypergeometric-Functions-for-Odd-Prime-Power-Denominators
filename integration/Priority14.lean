import NormalizedEulerInvolution
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/- The full group of automorphisms over the x-line, on the actual field. -/
namespace PaperIIExternal.NormalizedEuler
noncomputable section
universe u
variable (K : Type u) [Field K] (xi : K) (N : ℕ)
variable [Fact (Irreducible (kummerPolynomial K xi N))]
local notation "E" => EulerField K xi N
local notation "U" => uCoordinate K xi N
local notation "x₀" => xCoordinate K xi N
local notation "P" => kummerPolynomial K xi N
set_option maxHeartbeats 5000000

theorem deck_power_root (z : K) (hz : z^N = 1) (i : ℕ) : (z^i)^N = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]

theorem deck_over_x [NeZero N] (z : K) (hz : IsPrimitiveRoot z N)
    (f : E →ₐ[K] E) (hx : f x₀ = x₀) :
    ∃! i : Fin N, f = deckHom K xi N (z^i.val) (deck_power_root K N z hz.pow_eq_one i.val) := by
  let ι := AdjoinRoot.ofAlgHom K P
  have fixed : f.comp ι = ι := ratFunc_algHom_ext K _ _ hx
  have hu := uCoordinate_ne_zero K xi N (NeZero.ne N)
  have hpow : (f U / U)^N = 1 := by
    rw [div_pow, ← map_pow, uCoordinate_pow]
    have h : f (ι (radicand K xi)) = ι (radicand K xi) :=
      DFunLike.congr_fun fixed _
    change f (ι (radicand K xi)) / ι (radicand K xi) = 1
    rw [h]
    apply div_self
    change algebraMap (RatFunc K) E (radicand K xi) ≠ 0
    rw [← uCoordinate_pow]
    exact pow_ne_zero _ hu
  have hζ := hz.map_of_injective (algebraMap K E).injective
  obtain ⟨i,hi,he⟩ := hζ.eq_pow_of_pow_eq_one hpow
  have eq : f = deckHom K xi N (z^i) (deck_power_root K N z hz.pow_eq_one i) := by
    apply AdjoinRoot.algHom_ext'
    · apply ratFunc_algHom_ext K
      change f x₀ = deckHom K xi N (z^i) (deck_power_root K N z hz.pow_eq_one i) x₀
      rw [hx, deckHom_x]
    · change f U = deckHom K xi N (z^i) (deck_power_root K N z hz.pow_eq_one i) U
      rw [deckHom_u, map_pow]
      exact (div_eq_iff hu).mp he.symm
  refine ⟨⟨i,hi⟩,eq,?_⟩
  intro j hj
  have e := DFunLike.congr_fun (hj.symm.trans eq) U
  rw [deckHom_u,deckHom_u] at e
  exact Fin.ext (hz.pow_inj j.isLt hi ((algebraMap K E).injective (mul_right_cancel₀ hu e)))

theorem deck_over_x_classification [NeZero N] (z : K) (hz : IsPrimitiveRoot z N) :
    Nonempty (Fin N ≃ {f : E ≃ₐ[K] E // f x₀ = x₀}) := by
  have nz : z ≠ 0 := by
    intro he
    have h := hz.pow_eq_one
    rw [he,zero_pow (NeZero.ne N)] at h
    exact zero_ne_one h
  let σ (i : Fin N) : {f : E ≃ₐ[K] E // f x₀ = x₀} :=
    ⟨eulerDeck K xi N (z^i.val) (deck_power_root K N z hz.pow_eq_one i.val)
      (pow_ne_zero _ nz), deckHom_x K xi N (z^i.val) (deck_power_root K N z hz.pow_eq_one i.val)⟩
  refine ⟨Equiv.ofBijective σ ⟨?_,?_⟩⟩
  · intro i j e
    have h := congrArg (fun a : {f : E ≃ₐ[K] E // f x₀ = x₀} => a.val U) e
    change deckHom K xi N (z^i.val) (deck_power_root K N z hz.pow_eq_one i.val) U =
      deckHom K xi N (z^j.val) (deck_power_root K N z hz.pow_eq_one j.val) U at h
    rw [deckHom_u,deckHom_u] at h
    exact Fin.ext (hz.pow_inj i.isLt j.isLt ((algebraMap K E).injective
      (mul_right_cancel₀ (uCoordinate_ne_zero K xi N (NeZero.ne N)) h)))
  · rintro ⟨f,hf⟩
    obtain ⟨i,hi,_⟩ := deck_over_x K xi N z hz f.toAlgHom hf
    refine ⟨i,Subtype.ext ?_⟩
    apply AlgEquiv.ext
    intro y
    exact DFunLike.congr_fun hi.symm y
end
end PaperIIExternal.NormalizedEuler
#print axioms PaperIIExternal.NormalizedEuler.deck_power_root
#print axioms PaperIIExternal.NormalizedEuler.deck_over_x
#print axioms PaperIIExternal.NormalizedEuler.deck_over_x_classification
