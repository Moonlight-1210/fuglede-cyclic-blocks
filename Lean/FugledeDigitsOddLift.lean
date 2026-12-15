import FugledeDigitsOdd

/-! Genuine group quotients lift a fixed complement by taking its full
preimage. In particular this applies to the odd direct factor projection. -/

namespace Fuglede.Digits
open Fuglede.Cyclic

variable {X : Type*} {N H K : ℕ} {A B : X → ℕ}

theorem quotient_iff (h : K ∣ N) (A : X → ℕ) (C : Set (ZMod K)) :
    Tiles (fun i => (A i : ZMod N)) ((ZMod.castHom h (ZMod K)) ⁻¹' C) ↔
    Tiles (fun i => ((A i % K : ℕ) : ZMod K)) C := by
  simp only [Tiles,Set.mem_preimage,map_sub,map_natCast,ZMod.natCast_mod]
  constructor
  · intro he z
    obtain ⟨x,rfl⟩ := ZMod.castHom_surjective h z
    exact he x
  · exact fun he x => he _

variable [Fintype X] [DecidableEq X]

/-- The column projection is still a spectrum and a complement can be
lifted uniformly over all the row sets sharing that spectrum. -/
theorem odd_common (hn : 0 < N) (he : N = H*K) (ho : Odd H) (hc : H.Coprime K)
    (hcard : H.Coprime (Fintype.card X)) (hm : Fintype.card X ≠ 0)
    (B : X → ℕ) (C : Set (ZMod K))
    (hC : ∀ V : X → ℕ, (∀ i, V i < K) →
      rows (standard K) V (fun j => B j % K) → Tiles (fun i => (V i : ZMod K)) C) :
    ∀ A : X → ℕ, (∀ i, A i < N) → rows (standard N) A B →
      Tiles (fun i => (A i : ZMod N))
        ((ZMod.castHom (show K ∣ N by rw [he]; exact dvd_mul_left _ _) (ZMod K)) ⁻¹' C) := by
  intro A hA hr
  have hk : 0 < K := Nat.pos_of_ne_zero (fun h => by rw [he,h,mul_zero] at hn; omega)
  rw [quotient_iff]
  exact hC _ (fun i => Nat.mod_lt _ hk) (odd_project hn he ho hc hcard hA hr hm)

#print axioms quotient_iff
#print axioms odd_common
end Fuglede.Digits

