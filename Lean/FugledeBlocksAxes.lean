import FugledeBlocksEdge

/-! Ambient projection identities for native cyclic Fourier pairs. -/

open Matrix Finset Fuglede.Cyclic
namespace Fuglede.Blocks
noncomputable section

variable {p h l N w : ℕ} {ζ : ℂ}
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {A B : X → ℕ}

omit [Fintype X] in
theorem axis_star (A : X → ℕ) (d u : ℕ) : star (axis A d u) = axis A d u := by
  unfold axis
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp

theorem axis_idem (A : X → ℕ) (d u : ℕ) : axis A d u * axis A d u = axis A d u := by
  rw [axis, diagonal_mul_diagonal]
  congr 1
  funext x
  split <;> simp

omit [DecidableEq X] in
theorem back_star (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (A B : X → ℕ) :
    back ζ A B = (Fintype.card X : ℂ)⁻¹ • star (fourier ζ A B) := by
  ext x y
  have h : star ((ζ^A y)^B x) = ((ζ^A y)^B x)⁻¹ := by
    rw [← pow_mul]
    exact eq_inv_of_mul_eq_one_right (phase_root hn hz _)
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    fourier, back, Matrix.of_apply, Matrix.of_apply, h, div_eq_mul_inv, mul_comm]

def push (ζ : ℂ) (A B : X → ℕ) (M : Matrix X X ℂ) : Matrix X X ℂ :=
  fourier ζ A B * M * back ζ A B

omit [DecidableEq X] in
theorem push_star (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (A B : X → ℕ)
    (M : Matrix X X ℂ) : star (push ζ A B M) = push ζ A B (star M) := by
  simp only [push, back_star hn hz, Matrix.mul_smul, star_smul, star_inv₀, star_natCast,
    star_mul, star_star, Matrix.mul_assoc]

theorem push_mul (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (hr : rows ζ A B)
    (hm : Fintype.card X ≠ 0) (M V : Matrix X X ℂ) :
    push ζ A B M * push ζ A B V = push ζ A B (M * V) := by
  have h := inverses hn hz hr (Equiv.refl X) hm
  simp only [push, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (back ζ A B), h, Matrix.one_mul]

theorem push_children {I : Type*} [Fintype I] {R : Matrix X X ℂ} {P : I → Matrix X X ℂ}
    (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (hr : rows ζ A B) (hm : Fintype.card X ≠ 0)
    (h : Children R P) : Children (push ζ A B R) (fun i => push ζ A B (P i)) where
  adj := by intro i; rw [push_star hn hz, h.adj]
  idem := by intro i; rw [push_mul hn hz hr hm, h.idem]
  orth := by
    intro i j hij
    rw [push_mul hn hz hr hm, h.orth _ _ hij, push, Matrix.mul_zero, Matrix.zero_mul]
  total := by
    unfold push
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h.total]

theorem commuting (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hw : N = p^h*w*p^l) (hA : ∀ i, A i < N) (hr : rows ζ A B) (u v : ℕ) :
    axis A (p^h) u * dualAxis ζ A B (p^l) v =
      dualAxis ζ A B (p^l) v * axis A (p^h) u := by
  ext x y
  rw [axis, diagonal_mul, mul_diagonal, dual_entry]
  by_cases he : A x % p^h = A y % p^h
  · rw [he, mul_comm]
  · rw [opposite_sum hn hz hA hr hp hw (dvd_mul_right _ _) he v, mul_zero, zero_mul]

theorem trace_count (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (A B : X → ℕ) (d u e v : ℕ) :
    (axis A d u * dualAxis ζ A B e v).trace =
      (↑(fibre A d u).card : ℂ) * (↑(fibre B e v).card : ℂ) / Fintype.card X := by
  have hdiag : ∀ x, dualAxis ζ A B e v x x =
      (↑(fibre B e v).card : ℂ) / Fintype.card X := by
    intro x
    have hne (y : X) : (ζ ^ A x) ^ B y ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne'))
    rw [dual_entry]
    simp only [fourier, back, Matrix.of_apply, ← mul_div_assoc, mul_inv_cancel₀ (hne _),
      sum_const, nsmul_eq_mul, mul_one]
  simp only [axis, Matrix.trace, diag_apply, diagonal_mul, hdiag, ite_mul, one_mul, zero_mul,
    ← sum_filter, sum_const, nsmul_eq_mul]
  rw [← mul_div_assoc]
  rfl

theorem child_implies_parent {x u d : ℕ}
    (he : x % p^(h+1) = (u + p^h * d) % p^(h+1)) :
    x % p^h = u % p^h := by
  have ht := Nat.ModEq.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ _)) he
  simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using ht

#print axioms commuting
#print axioms trace_count

end
end Fuglede.Blocks



