import FugledeBlocksCorner

/-!
# Passing from ambient residue projections to a parent corner

There are only two commuting cuts. The two child resolutions may fail
to commute with each other. In the common parent both the first and the
second child products agree exactly with their uncompressed versions.
-/

namespace Fuglede.Blocks
open Matrix Finset

variable {I R : Type*} [Fintype I] [Ring R] [StarRing R]
variable {A B : R} {P S : I → R}

theorem Children.meet (p : Children A P) (s : Children B S)
    (hp : ∀ i, P i * B = B * P i) :
    Children (A * B) (fun i => P i * B) where
  adj := by intro i; rw [star_mul, p.adj, s.parent.2, hp]
  idem := by
    intro i
    rw [← mul_assoc, mul_assoc (P i) B, ← hp, ← mul_assoc, p.idem, mul_assoc, s.parent.1]
  orth := by
    intro i t hit
    rw [← mul_assoc, mul_assoc (P i) B, ← hp, ← mul_assoc, p.orth _ _ hit, zero_mul, zero_mul]
  total := by rw [← sum_mul, p.total]

theorem Children.total_comm (p : Children A P) (hp : ∀ i, P i * B = B * P i) :
    A * B = B * A := by
  rw [← p.total, sum_mul, mul_sum]
  exact Fintype.sum_congr _ _ hp

theorem meet_pair (p : Children A P) (s : Children B S)
    (hs : ∀ j, S j * A = A * S j) (i j : I) :
    P i * B * (S j * A) = P i * S j := by
  rw [← mul_assoc, mul_assoc (P i) B, s.left, mul_assoc, hs, ← mul_assoc, p.right]

theorem meet_triple (p : Children A P) (s : Children B S)
    (hp : ∀ i, P i * B = B * P i) (hs : ∀ j, S j * A = A * S j) (i j t : I) :
    P i * B * (S j * A) * (P t * B) = P i * S j * P t := by
  rw [meet_pair p s hs, hp, ← mul_assoc, mul_assoc (P i), s.right]

variable [Algebra ℂ R] {H : I → I → ℂ}

theorem meet_common (p : Children A P) (s : Children B S)
    (hp : ∀ i, P i * B = B * P i) (hs : ∀ j, S j * A = A * S j) (hc : Common P S H) :
    Common (fun i => P i * B) (fun j => S j * A) H := by
  intro i t hit j k
  rw [meet_triple p s hp hs, meet_triple p s hp hs]
  exact hc _ _ hit j k

theorem meet_transition (p : Children A P) (s : Children B S)
    (hs : ∀ j, S j * A = A * S j) (H Z : I → I → ℂ) :
    transition (fun i => P i * B) (fun j => S j * A) H Z = transition P S H Z := by
  simp only [transition, meet_pair p s hs]

theorem ambient_support (p : Children A P) (s : Children B S)
    (hp : ∀ i, P i * B = B * P i) (hs : ∀ j, S j * A = A * S j) (H Z : I → I → ℂ) :
    A * B * transition P S H Z = transition P S H Z ∧
      transition P S H Z * (A * B) = transition P S H Z := by
  have hs' := s.meet p hs
  rw [s.total_comm hs] at hs'
  rw [← meet_transition p s hs]
  exact support (p.meet s hp) hs' _ _

variable {X : Type*} [Fintype X] [DecidableEq X] [DecidableEq I]
  {A B : Matrix X X ℂ} {P S : I → Matrix X X ℂ}

/-- Local determinant with ambient children. The two hypotheses hp and hs
are the two commuting cuts on either side of the critical digit. -/
theorem ambient_determinant (p : Children A P) (s : Children B S)
    (hp : ∀ i, P i * B = B * P i) (hs : ∀ j, S j * A = A * S j)
    (hH : Hadamard H) (hc : Common P S H) (hn : 2 < Fintype.card I) :
    ∃ d : ℕ, ∃ r : I → I → ℕ, ∃ c : ℂ, c ≠ 0 ∧
      dim (A * B) = Fintype.card I * d + ∑ i, ∑ j, r i j ∧
      (∀ i j, (P i * S j).trace = (r i j : ℂ) + (d : ℂ) / (Fintype.card I : ℂ)) ∧
      ∀ Z : Matrix I I ℂ, (1 - A * B + transition P S H Z).det = c * Z.det ^ d *
        ∏ i, ∏ j, Z i j ^ r i j := by
  have hs' := s.meet p hs
  rw [s.total_comm hs] at hs'
  obtain ⟨d,r,c,hc0,hd,ht,hdet⟩ := parent_determinant (p.meet s hp) hs' hH
    (meet_common p s hp hs hc) hn
  refine ⟨d,r,c,hc0,hd,?_,?_⟩
  · simpa only [meet_pair p s hs] using ht
  · intro Z
    rw [← meet_transition p s hs H Z]
    exact hdet Z

#print axioms ambient_determinant

end Fuglede.Blocks


