import FugledeWidth
import FugledeWidthTree
import Mathlib.Algebra.GCDMonoid.Finset

/-! Divisor chains attached canonically to the two prefix trees. -/

namespace Fuglede.Width
open Fuglede.Cyclic Fuglede.Height Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] {A : X → ℕ} {B : Y → ℕ}
  {p h l a N : ℕ}

def mass (A : X → ℕ) (p h : ℕ) : ℕ :=
  univ.gcd (fun i => (fibre A (p^h) (A i)).card)

def side (A : X → ℕ) (p h : ℕ) : ℕ := Fintype.card X / mass A p h

theorem mass_dvd (A : X → ℕ) (p h u : ℕ) : mass A p h ∣ (fibre A (p^h) u).card := by
  by_cases he : (fibre A (p^h) u).Nonempty
  · obtain ⟨i,hi⟩ := he
    have hu : A i % p^h = u % p^h := (mem_filter.mp hi).2
    have hf : fibre A (p^h) u = fibre A (p^h) (A i) := by simp only [fibre,hu]
    rw [hf]
    exact gcd_dvd (mem_univ i)
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
    exact dvd_zero _

theorem mass_total (A : X → ℕ) (p h : ℕ) : mass A p h ∣ Fintype.card X := by
  rw [← card_univ,card_eq_sum_card_image (fun i => A i % p^h) univ]
  apply dvd_sum
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact mass_dvd A p h (A i)

theorem mass_pos (A : X → ℕ) (p h : ℕ) (hm : Fintype.card X ≠ 0) : 0 < mass A p h :=
  Nat.pos_of_dvd_of_pos (mass_total A p h) (Nat.pos_of_ne_zero hm)

theorem side_mul (A : X → ℕ) (p h : ℕ) : side A p h * mass A p h = Fintype.card X :=
  Nat.div_mul_cancel (mass_total A p h)

theorem side_dvd (A : X → ℕ) (p h : ℕ) : side A p h ∣ Fintype.card X :=
  ⟨mass A p h,(side_mul A p h).symm⟩

theorem chain (hp : p.Prime) (A : X → ℕ) (h : ℕ) : side A p h ∣ side A p (h+1) := by
  apply Nat.div_dvd_div_left (mass_total ..)
  apply Finset.dvd_gcd
  intro i _
  rw [Fuglede.Three.tree_sum hp]
  exact dvd_sum (fun _ _ => mass_dvd ..)

theorem width_le (A : X → ℕ) (p h : ℕ) (hm : Fintype.card X ≠ 0) :
    width A p h ≤ side A p h := by
  obtain ⟨u,hu,ha⟩ := light A p h hm
  exact (Nat.le_div_iff_mul_le (mass_pos A p h hm)).mpr
    ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hu (mass_dvd A p h u))).trans ha)

theorem cross_gcd (p h l : ℕ) (A : X → ℕ) (B : Y → ℕ) (m : ℕ)
    (hc : ∀ u v, m ∣ (fibre A (p^h) u).card * (fibre B (p^l) v).card) :
    m ∣ mass A p h * mass B p l := by
  have hnorm (x : ℕ) : normalize x = x := by simp
  rw [← hnorm (mass B p l)]
  unfold mass
  rw [← Finset.gcd_mul_right]
  apply Finset.dvd_gcd
  intro i _
  rw [← hnorm (fibre A (p^h) (A i)).card]
  rw [← Finset.gcd_mul_left]
  exact Finset.dvd_gcd (fun j _ => hc _ _)

variable [DecidableEq X] [DecidableEq Y] {ζ : ℂ}

theorem chain_cut (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hd : p^a ∣ N) (hA : ∀ z, A z < N) (hr : rows ζ A B)
    (e : X ≃ Y) (hm : Fintype.card X ≠ 0) (hcut : h+l ≤ a) :
    side A p h * side B p l ∣ Fintype.card X := by
  have hh : p^h*p^l ∣ N := by rw [← pow_add]; exact dvd_trans (Nat.pow_dvd_pow p hcut) hd
  obtain ⟨D,hD⟩ := hh
  have hN : N = (p^h*D)*p^l := by rw [hD,mul_right_comm]
  have hc := cross_gcd p h l A B _ (spectral_crossed hn hz hA hr e hm hp hN (dvd_mul_right (p^h) D))
  have hc' := (Nat.div_dvd_iff_dvd_mul (mass_total A p h) (mass_pos A p h hm)).mpr hc
  rw [mul_comm,← Fintype.card_congr e.symm,← side_mul B p l]
  exact mul_dvd_mul_left _ hc'

#print axioms chain
#print axioms chain_cut
end Fuglede.Width




