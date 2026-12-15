import FugledeBlocksGrid
import FugledeDigitsSplit

/-! The two commuting cuts and the relabelling of the Fourier axis. -/

namespace Fuglede.Blocks
open Matrix Finset Fuglede.Cyclic Fuglede.Digits
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
  {p a h l N w : ℕ} {ζ : ℂ} {A B y : X → ℕ}

theorem kids (hp : p.Prime) (h u : ℕ) (A : X → ℕ) :
    Children (axis A (p^h) u) (rowKids p h u A) := by
  let f (x : X) (i : Fin p) := A x % p^(h+1) = (u + p^h * i.val) % p^(h+1)
  have hs (x : X) (hx : A x % p^h = u % p^h) : ∃! i, f x i := by
    simpa only [f, one_mul] using residue_split p h 1 hp hp.not_dvd_one u (A x) hx
  refine ⟨fun _ => axis_star _ _ _, fun _ => axis_idem _ _ _, ?_, ?_⟩
  · intro i j hij
    unfold rowKids axis
    rw [diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    funext x
    by_cases hi : f x i
    · have hj : ¬ f x j := fun hj => hij ((hs x (child_implies_parent hi)).unique hi hj)
      rw [if_neg hj, mul_zero]
    · rw [if_neg hi, zero_mul]
  · ext x z
    simp only [rowKids, axis, Matrix.sum_apply, diagonal_apply]
    by_cases hxz : x = z
    · subst z
      simp only [if_true]
      by_cases hx : A x % p^h = u % p^h
      · obtain ⟨i,hi,huni⟩ := hs x hx
        rw [if_pos hx, Fintype.sum_eq_single i]
        · rw [if_pos hi]
        · intro j hj
          rw [if_neg (show ¬ f x j from fun hh => hj (huni j hh))]
      · rw [if_neg hx]
        apply sum_eq_zero
        intro j _
        rw [if_neg (show ¬ f x j from fun hh => hx (child_implies_parent hh))]
    · simp [hxz]

omit [Fintype X] in
theorem scaled_axis (hp : p.Prime) (hw : ¬ p ∣ w)
    (hy : ∀ x, B x ≡ w * y x [MOD p^a]) (hl : l ≤ a) (v : ℕ) :
    axis B (p^l) (w*v) = axis y (p^l) v := by
  unfold axis
  congr 1
  funext x
  have h : B x ≡ w*y x [MOD p^l] := (hy x).of_dvd (Nat.pow_dvd_pow p hl)
  have hc : (B x ≡ w*v [MOD p^l]) ↔ (y x ≡ v [MOD p^l]) := by
    constructor
    · intro hv
      exact Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hw).pow_left l)
        (h.symm.trans hv)
    · exact fun hv => h.trans (hv.mul_left w)
  simp only [Nat.ModEq] at hc
  simp only [hc]

theorem scaled_children (hp : p.Prime) (hw : ¬ p ∣ w)
    (hy : ∀ x, B x ≡ w * y x [MOD p^a]) (hl : l + 1 ≤ a)
    (v : ℕ) (ζ : ℂ) (A : X → ℕ) :
    colKids p l w (w*v) ζ A B =
      fun j => push ζ A B (rowKids p l v y j) := by
  funext j
  unfold colKids dualAxis push rowKids
  rw [show w*v+p^l*(w*j.val) = w*(v+p^l*j.val) from by ring, scaled_axis hp hw hy hl]

theorem cut_order (he : N = p^a*w) (hl : h+l ≤ a) :
    N = p^h*(p^(a-(h+l))*w)*p^l := by
  rw [he]
  calc
    p^a*w = (p^(h+l)*p^(a-(h+l)))*w := by rw [← pow_add, Nat.add_sub_of_le hl]
    _ = _ := by rw [pow_add]; ring

theorem scaled_commuting (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (he : N = p^a*w) (hw : ¬ p ∣ w)
    (hA : ∀ i, A i < N) (hr : rows ζ A B)
    (hy : ∀ z, B z ≡ w*y z [MOD p^a]) (h l : ℕ) (hl : h+l ≤ a) (u v : ℕ) :
    axis A (p^h) u * push ζ A B (axis y (p^l) v) =
      push ζ A B (axis y (p^l) v) * axis A (p^h) u := by
  rw [← scaled_axis hp hw hy (show l ≤ a by omega)]
  exact commuting hp hn hz (cut_order he hl) hA hr u (w*v)

theorem critical_order (he : N = p^a*w) (hl : h+(l+1) = a) :
    N = p^h*w*p^(l+1) := by
  rw [he, ← hl, pow_add]
  ring

theorem scaled_common (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (he : N = p^a*w) (hw : ¬ p ∣ w)
    (hA : ∀ i, A i < N) (hr : rows ζ A B)
    (hy : ∀ z, B z ≡ w*y z [MOD p^a]) (hl : h+(l+1) = a) (u v : ℕ) :
    Common (rowKids p h u A) (fun j => push ζ A B (rowKids p l v y j))
      (fourierMask (edgeRoot p h l w ζ)) := by
  rw [← scaled_children hp hw hy (show l+1 ≤ a by omega)]
  exact cyclic_common hp hn hz (critical_order he hl) hA hr _ _

#print axioms kids
#print axioms scaled_common

end
end Fuglede.Blocks



