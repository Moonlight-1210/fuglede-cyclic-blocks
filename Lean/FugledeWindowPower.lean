import FugledeWindow
import FugledeThreePower

/-! Common complements for sums of arbitrary window factors and
prime-power transversals. The complement is independent of the rows. -/
open Finset
namespace Fuglede.Window
open Cyclic Digits Three
variable {N H u r c e : ℕ} [NeZero N]
variable {I K : Type*} [Fintype I] [Fintype K]

def band (hr : r.Prime) (c e : ℕ) (t : Fin (r^e)) : Set (ZMod N) :=
  {g | Three.label (r^c) (r^e) (pow_pos hr.pos e) g = t}

omit [Fintype I] in
theorem power_universal
    (hr : r.Prime) (hn : 0 < N) (he : N = H * (2^u * r^(c+e)))
    (ho : Odd H) (hc : H.Coprime (2^u * r^(c+e))) (h2 : u = 0 ∨ ¬ 2 ∣ r^e)
    (F : Fin (r^e) → ℕ) (hf : ∀ i, F i % r^e = i.val)
    (A : I → ℕ) (hA : ∀ i, A i < N) (t : Fin (r^e)) :
    UniversalOn A F (standard N) (band hr c e t : Set (ZMod N)) := by
  intro T hT hs g
  have hcard := hT.trans (Fintype.card_fin _)
  have hinj := (power_capacity hr hn he ho hc h2 F hf (fun i : T => A i.val)
    (fun i => hA i.val) hs g).2 hcard
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj,hT⟩
  obtain ⟨i,hi⟩ := hbij.2 t
  exact ⟨i,hi,fun j hj => hinj (Eq.trans hj hi.symm)⟩

/-- The same set tiles every spectrum of S+F, for every band label.
No conditions on the number of distinct prime factors of the modulus. -/
theorem power_intersection
    (hr : r.Prime) (hn : 0 < N) (he : N = H * (2^u * r^(c+e)))
    (ho : Odd H) (hc : H.Coprime (2^u * r^(c+e))) (h2 : u = 0 ∨ ¬ 2 ∣ r^e)
    (F : Fin (r^e) → ℕ) (hf : ∀ i, F i % r^e = i.val)
    (S : K → ℕ) (L : Finset (ZMod N)) (hl : Free (standard N) S L)
    (hL : Fintype.card K * L.card = N)
    (A : I → ℕ) (hA : ∀ i, A i < N)
    (ha : Fintype.card I = Fintype.card K * r^e)
    (hs : rows (standard N) A (sumList S F)) (t : Fin (r^e)) :
    Tiles (fun i => (A i : ZMod N)) ((L : Set (ZMod N)) ∩ band hr c e t) := by
  apply intersection L hl _ hL (Complex.exp_ne_zero _) _ hs _
    (power_universal hr hn he ho hc h2 F hf A hA t)
  · rw [Fintype.card_fin]
    exact ha
  · rw [Fintype.card_fin]
    exact (pow_pos hr.pos _).ne'

#print axioms power_universal
#print axioms power_intersection
end Fuglede.Window
