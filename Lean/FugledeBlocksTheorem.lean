import FugledeBlocksJoin
import FugledeDigitsInput

/-!
# Cyclic spectral pairs, one prime at a time

The entry theorem starts from the native cyclic Fourier row sums.
It needs no assembly, projection, shape, trace, or divisibility premise.
The same multiplicities are used in every conclusion.
-/

namespace Fuglede.Blocks
open Matrix Finset Fuglede.Cyclic Fuglede.Digits
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
  {p a N w : ℕ} {A B : X → ℕ}

/-- Witnesses for a complete single-prime reduction of a cyclic Fourier
minor. Each unused parent has rank zero. The independent mask variables
are indexed using standard product coordinates. -/
structure Reduction (hp : 0 < p) (a N w : ℕ) (A B : X → ℕ) where
  y : X → ℕ
  b : X → ℕ
  scaled : ∀ j, B j ≡ w*y j [MOD p^a]
  trans : ∀ j, B j ≡ p^a*b j [MOD w]
  A0 : Matrix X X ℂ
  transverse : ∀ i j, A0 i j = (standard w)^(A i * b j)
  flat : Flat A0
  int : ∀ i j, IsIntegral ℤ (A0 i j)
  reconstruct : kernel p a A0 A y = fourier (standard N) A B
  orth : Orth (kernel p a A0 A y)
  c : ℂ
  d : Parent p a → ℕ
  r : Parent p a → Fin p → Fin p → ℕ
  shape : Shape (paths hp a A0 A y) c d r
  nonzero : c ≠ 0
  integral : IsIntegral ℤ c
  divides : p^(p*∑ g, d g) ∣ (Fintype.card X)^(Fintype.card X)
  bound : p*(∑ g, d g) ≤ Fintype.card X * (Fintype.card X).factorization p
  size : ∀ g, dim (gridD (fourier (standard N) A B) (back (standard N) A B) A y g) =
    p * d g + ∑ i, ∑ j, r g i j
  counts : ∀ g i j, p * ((if valid g then rowCount A g i else 0) * columnCount w B g j) =
    Fintype.card X * (p * r g i j + d g)
  crossed : ∀ g t : Parent p a, g.1.val < t.1.val → ∀ i j,
    Fintype.card X ∣ (if valid g then rowCount A g i else 0) * columnCount w B t j
  deletion : ∀ ks : List ℕ, (∀ k ∈ ks, k < a) → ks.Pairwise (· < ·) → ∀ f,
    (Orth (shorter p a A0 A y ks f) ↔ ∀ g, g.1.val ∉ ks → d g = 0) ∧
    ((shorter p a A0 A y ks f).det ≠ 0 ↔ ∀ g, g.1.val ∉ ks → d g = 0)
  small : Fintype.card X < p^2 →
    ∃ ks : List ℕ, ks.length ≤ 1 ∧ (∀ k ∈ ks, k < a) ∧ ks.Pairwise (· < ·) ∧
      (∀ g, g.1.val ∉ ks → d g = 0) ∧ ∀ f, Orth (shorter p a A0 A y ks f)

/-- From the cyclic spectral-pair hypothesis to the simultaneous
determinant, valuation, counts, and deletion conclusions. -/
theorem cyclic_reduction (hp : p.Prime) (hbig : 2 < p) (hn : 0 < N)
    (he : N = p^a*w) (hw : ¬ p ∣ w) (hA : ∀ i, A i < N)
    (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0) :
    Nonempty (Reduction hp.pos a N w A B) := by
  obtain ⟨hz,hroot,y,b,A0,hy,hb,hA0,hflat,hint,hκ,hu⟩ := cyclic_input hp hn he hw hr hm
  have hi := inverses hn hz hr (Equiv.refl X) hm
  have hchain := grid_chain hp.pos (fourier (standard N) A B) (back (standard N) A B)
    A0 A y hκ hi (scaled_commuting hp hn hz he hw hA hr hy)
  obtain ⟨c,d,r,hs,hsize,hcount,hcross⟩ :=
    join hp hbig hn hz he hw hroot hA hr hm hy A0 hchain
  obtain ⟨hc,hd,hbnd⟩ := total_bound hp hm hflat hint hu hs
  have hc0 : c ≠ 0 := by
    intro hzero
    apply hu.det_ne_zero hm
    rw [← full_character hp.pos, hs, hzero, zero_mul, zero_mul]
  refine ⟨⟨y,b,hy,hb,A0,hA0,hflat,hint,hκ,hu,c,d,r,hs,hc0,hc,hd,hbnd,hsize,hcount,hcross,
    simultaneous hp.one_lt hm hflat hu hs,?_⟩⟩
  intro hsmall
  let i : Fin p := ⟨0,hp.pos⟩
  exact small_size hp hm hsmall hflat hint hu hs
    (fun g => if valid g then rowCount A g i else 0) (fun g => columnCount w B g i)
    (fun g => r g i i) (fun g => hcount g i i) (fun g t h => hcross g t h i i)

namespace Reduction
variable {hp : 0 < p} (R : Reduction hp a N w A B)

/-- No two different levels can be active. -/
theorem one_level (hsmall : Fintype.card X < p^2) (g t : Parent p a)
    (hg : 0 < R.d g) (ht : 0 < R.d t) : g.1.val = t.1.val := by
  obtain ⟨ks,hlen,_,_,hd,_⟩ := R.small hsmall
  have hg' : g.1.val ∈ ks := by by_contra hc; exact hg.ne' (hd g hc)
  have ht' : t.1.val ∈ ks := by by_contra hc; exact ht.ne' (hd t hc)
  cases ks with
  | nil => simp at hg'
  | cons k ks =>
    have h : ks = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    rw [h, List.mem_singleton] at hg' ht'
    exact hg'.trans ht'.symm

theorem none_active (h : ¬ p ∣ Fintype.card X) (g : Parent p a) : R.d g = 0 := by
  have h1 := (Nat.mul_le_mul_left p
    (single_le_sum (f:=R.d) (fun _ _ => Nat.zero_le _) (mem_univ g))).trans R.bound
  rw [Nat.factorization_eq_zero_of_not_dvd h, mul_zero] at h1
  by_contra hn
  exact (not_le.mpr (Nat.mul_pos hp (Nat.pos_of_ne_zero hn))) h1

theorem delete_all (h : ¬ p ∣ Fintype.card X) : Orth R.A0 := by
  have hh := (R.deletion [] (by simp) (by simp) (fun _ _ => 0)).1.mpr
    (fun g _ => R.none_active h g)
  have he : shorter p a R.A0 A R.y [] (fun _ _ => 0) = R.A0 := by
    ext i j
    simp [shorter, kernel, pack, rpack]
  rwa [he] at hh

end Reduction

#print axioms cyclic_reduction
#print axioms Reduction.one_level
#print axioms Reduction.delete_all

end
end Fuglede.Blocks

