import FugledeFixed
import FugledeComplement
import FugledeTiling
import FugledeBinaryCharacter

/-! The finite verification implication includes an actual tiling complement. -/
namespace Fuglede.Global
open Finset Cyclic Digits

variable {X : Type*} [Fintype X] {N : ℕ} {A B : X → ℕ}

theorem CM.tile [NeZero N] (hm : Fintype.card X ≠ 0) (h : CM N A) :
    ∃ T : Set (ZMod N), Tiles (fun i => (A i : ZMod N)) T := by
  obtain ⟨Y,hY,C,hc,hz⟩ := complement (NeZero.pos _) hm h
  refine ⟨_,tile_of_cover A C hc ?_⟩
  intro t ht hlt
  let z := standard N ^ t
  let d := orderOf z
  obtain ⟨hd,hr,hle⟩ := order_data ht hlt
  by_cases hbase : ∀ p ∈ d.primeFactors, Zero N A p (d.factorization p - 1)
  · exact Or.inl (h.vanish hle hr hbase)
  push Not at hbase
  obtain ⟨p,hp,hno⟩ := hbase
  obtain ⟨hp',hdiv,_⟩ := Nat.mem_primeFactors.mp hp
  exact Or.inr (hz d hd z hr p hp' hdiv hno)

/-- For this cardinality, it suffices to prove CM at just the indicated
modulus. No tiling-to-CM implication is used. -/
theorem finite_to_tiling (hm : Fintype.card X ≠ 0)
    (check : Test X (modulus (Fintype.card X)))
    [NeZero N] (hA : ∀ i, A i < N) (hr : rows (standard N) A B) :
    ∃ T : Set (ZMod N), Function.Bijective (fun z : X × T => (A z.1 : ZMod N) + z.2.val) := by
  have hn := NeZero.pos N
  have hcm := ((fixed_cardinality hm).mpr check N hn).apply hn hA hr
  obtain ⟨T,hT⟩ := hcm.tile hm
  exact ⟨T,(tiles_iff_bijective _ _).mp hT⟩

#print axioms CM.tile
#print axioms finite_to_tiling
end Fuglede.Global
