import FugledeBlocksTheorem

/-! Injectivity of both compressed lists in canonical product coordinates. -/

open Matrix Fuglede.Digits
namespace Fuglede.Blocks.Reduction
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
  {p a N w : ℕ} {A B : X → ℕ} {hp : 0 < p} (R : Reduction hp a N w A B)

private theorem same_pow {b c d : ℕ} {z : ℂ} (hz : z^d = 1) (h : b ≡ c [MOD d]) :
    z^b = z^c := by
  rw [pow_eq_pow_mod b hz, pow_eq_pow_mod c hz, show b % d = c % d from h]

/-- This statement treats the labels as ordinary residues. In particular
the transverse modulus w may be one. -/
theorem injective (hw : 0 < w) (ks : List ℕ) (hks : ∀ k ∈ ks, k < a)
    (hord : ks.Pairwise (· < ·)) (hd : ∀ g, g.1.val ∉ ks → R.d g = 0)
    (f : ℕ → ℕ → ℕ) :
    Function.Injective (fun i => (pack p (updated p (A i) f) ks % p^ks.length, A i % w)) ∧
    Function.Injective (fun j => (rpack p (other p a (R.y j)) ks % p^ks.length, R.b j % w)) := by
  have hz : IsPrimitiveRoot (standard w) w := Complex.isPrimitiveRoot_exp _ hw.ne'
  have hq := (root_primitive hp ks.length).pow_eq_one
  have hne := (R.deletion ks hks hord f).2.mpr hd
  constructor
  · intro i t h
    by_contra hit
    apply hne
    apply Matrix.det_zero_of_row_eq hit
    funext j
    have hc : A i ≡ A t [MOD w] := congrArg Prod.snd h
    have hk : pack p (updated p (A i) f) ks ≡
        pack p (updated p (A t) f) ks [MOD p^ks.length] := congrArg Prod.fst h
    simp only [shorter, kernel, Matrix.of_apply, R.transverse]
    rw [same_pow hz.pow_eq_one (hc.mul_right (R.b j)),
      same_pow hq (hk.mul_right (rpack p (other p a (R.y j)) ks))]
  · intro j t h
    by_contra hjt
    apply hne
    apply Matrix.det_zero_of_column_eq hjt
    intro i
    have hc : R.b j ≡ R.b t [MOD w] := congrArg Prod.snd h
    have hk : rpack p (other p a (R.y j)) ks ≡
        rpack p (other p a (R.y t)) ks [MOD p^ks.length] := congrArg Prod.fst h
    simp only [shorter, kernel, Matrix.of_apply, R.transverse]
    rw [same_pow hz.pow_eq_one (hc.mul_left (A i)),
      same_pow hq (hk.mul_left (pack p (updated p (A i) f) ks))]

#print axioms injective
end
end Fuglede.Blocks.Reduction

