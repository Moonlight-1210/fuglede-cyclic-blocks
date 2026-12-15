import FugledeBlocksLocal
import FugledeDigitsAmbient
import FugledeDigitsBridge

/-! Ordered products of parent determinants for the native cyclic grid. -/

namespace Fuglede.Blocks
open Matrix Finset Fuglede.Cyclic Fuglede.Digits
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
  {p a h l N w : ℕ} {ζ : ℂ} {A B y : X → ℕ}

theorem axis_disjoint (x : X → ℕ) {d u v : ℕ} (hu : u < d) (hv : v < d) (h : u ≠ v) :
    axis x d u * axis x d v = 0 := by
  rw [axis, axis, diagonal_mul_diagonal, ← diagonal_zero]
  congr 1
  funext i
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  by_cases he : x i % d = u
  · rw [if_neg (show x i % d ≠ v from he ▸ h), mul_zero]
  · rw [if_neg he, zero_mul]

theorem grid_orth (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (he : N = p^a*w) (hw : ¬ p ∣ w)
    (hA : ∀ i, A i < N) (hr : rows ζ A B) (hm : Fintype.card X ≠ 0)
    (hy : ∀ z, B z ≡ w*y z [MOD p^a]) (g t : Parent p a)
    (hlevel : g.1.val = t.1.val) (hne : g ≠ t) :
    gridD (fourier ζ A B) (back ζ A B) A y g *
      gridD (fourier ζ A B) (back ζ A B) A y t = 0 := by
  by_cases hg : valid g
  · by_cases ht : valid t
    · have h1 : g.2.1.val ≠ t.2.1.val ∨ g.2.2.val ≠ t.2.2.val := by
        by_contra! e
        exact hne (Prod.ext (Fin.ext hlevel) (Prod.ext (Fin.ext e.1) (Fin.ext e.2)))
      unfold valid at hg ht
      rw [← hlevel] at ht
      have hc := scaled_commuting hp hn hz he hw hA hr hy g.1.val (opp a g.1.val)
        (by unfold opp; omega) t.2.1.val g.2.2.val
      rw [gridD, gridD, if_pos (show valid g from hg), if_pos
        (show valid t from by unfold valid; rw [← hlevel]; exact ht), ← hlevel]
      change axis A _ _ * push ζ A B (axis y _ _) * (axis A _ _ * push ζ A B (axis y _ _)) = 0
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (axis A _ _) (push _ _ _ _) (axis A _ _),
        ← hc, ← Matrix.mul_assoc, Matrix.mul_assoc]
      rcases h1 with h1 | h1
      · rw [axis_disjoint A hg.1 ht.1 h1, Matrix.zero_mul]
      · rw [push_mul hn hz hr hm, axis_disjoint y hg.2 ht.2 h1, push, Matrix.mul_zero,
          Matrix.zero_mul, Matrix.mul_zero]
    · rw [gridD, gridD, if_neg ht, Matrix.mul_zero]
  · rw [gridD, if_neg hg, Matrix.zero_mul]

theorem grid_crossed (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (he : N = p^a*w) (hA : ∀ i, A i < N) (hr : rows ζ A B) (hm : Fintype.card X ≠ 0)
    (g t : Parent p a) (i j : Fin p) (hlt : g.1.val < t.1.val) :
    Fintype.card X ∣ (if valid g then rowCount A g i else 0) * columnCount w B t j := by
  split
  · have h : (g.1.val + 1) + (opp a t.1.val + 1) ≤ a := by unfold opp; omega
    exact spectral_crossed hn hz hA hr (Equiv.refl X) hm hp (cut_order he h)
      (dvd_mul_right _ _) _ _
  · rw [zero_mul]
    exact dvd_zero _

/-- Full shape and all the arithmetic constraints for fixed lists x=A and
y=w⁻¹B. Here the single remaining matrix premise is the path identity. -/
theorem join (hp : p.Prime) (hbig : 2 < p) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (he : N = p^a*w) (hw : ¬ p ∣ w) (hr0 : ζ^w = root p a)
    (hA : ∀ i, A i < N) (hr : rows ζ A B) (hm : Fintype.card X ≠ 0)
    (hy : ∀ z, B z ≡ w*y z [MOD p^a]) (A0 : Matrix X X ℂ)
    (hchain : ∀ Z, (paths hp.pos a A0 A y).mask Z =
      Path.chain (ambientLayer (fun g : Parent p a => g.1.val)
        (gridD (fourier ζ A B) (back ζ A B) A y)
        (gridM (fourier ζ A B) (back ζ A B) A y) Z) a * fourier ζ A B) :
    ∃ c d r, Shape (paths hp.pos a A0 A y) c d r ∧
      (∀ g, dim (gridD (fourier ζ A B) (back ζ A B) A y g) =
        p * d g + ∑ i, ∑ j, r g i j) ∧
      (∀ g i j, p * ((if valid g then rowCount A g i else 0) * columnCount w B g j) =
        Fintype.card X * (p * r g i j + d g)) ∧
      (∀ g t : Parent p a, g.1.val < t.1.val → ∀ i j,
        Fintype.card X ∣ (if valid g then rowCount A g i else 0) * columnCount w B t j) := by
  let D := gridD (fourier ζ A B) (back ζ A B) A y (p := p) (a := a)
  let M := gridM (fourier ζ A B) (back ζ A B) A y (p := p) (a := a)
  have all := cyclic_parent hp hbig hn hz he hw hr0 hA hr hm hy
  have ex := fun g => (all g).2.2
  choose d r c h using ex
  have hdet := ambient_chain a (fun g : Parent p a => g.1.val) (fun g => g.1.isLt)
    D M (fun g => (all g).1) (grid_orth hp hn hz he hw hA hr hm hy)
    (fun g => (all g).2.1) c d r (fun g => (h g).2.2.2)
  refine ⟨(∏ g, c g) * (fourier ζ A B).det, d, r, ?_, fun g => (h g).2.1, ?_, ?_⟩
  · intro Z
    rw [hchain, det_mul, hdet]
    ring
  · intro g i j
    exact trace_cross hp.ne_zero hm ((h g).2.2.1 i j).symm
  · exact fun g t hlt i j => grid_crossed hp hn hz he hA hr hm g t i j hlt

#print axioms grid_orth
#print axioms grid_crossed
#print axioms join

end
end Fuglede.Blocks

