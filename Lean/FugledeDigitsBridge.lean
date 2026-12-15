import FugledeDigitsTheorem
import FugledeDigitsAssembly

/-! A single theorem from compatible Hadamard transitions to the
one-level conclusion, including the case of no active level. -/

namespace Fuglede.Digits
open Matrix Finset Fuglede.Blocks
variable {X : Type*} [Fintype X] [DecidableEq X] {p a : ℕ}

theorem trace_cross {s t u d m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0)
    (he : (u:ℂ) + (d:ℂ)/p = (s:ℂ)*t/m) :
    p * (s * t) = m * (p * u + d) := by
  have hp' : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hm' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hz : (p:ℂ) * (s * t : ℂ) = (m:ℂ) * (p * u + (d:ℂ)) := by
    field_simp at he
    linear_combination -he
  exact_mod_cast hz

/-- The trace hypothesis is needed only for one child per parent. The
dimensions and all multiplicities come from the local mask assumptions. -/
theorem Tower.reduction (M : Tower X (Fin p) (Parent p a))
    (hp : 0 < p) (hbig : 2 < p) (hprime : p.Prime) (hm : Fintype.card X ≠ 0)
    (A : Matrix X X ℂ) (x y : X → ℕ)
    (ha : Flat A) (hint : ∀ i j, IsIntegral ℤ (A i j))
    (hu : Orth (kernel p a A x y))
    (hchain : ∀ Z, (paths hp a A x y).mask Z =
      Path.chain (M.layer Z) M.depth * kernel p a A x y)
    (s t : Parent p a → ℕ) (i j : Parent p a → Fin p)
    (htr : ∀ g, (M.P g (i g) * gram (M.S g) (M.W g) (j g) * M.P g (i g)).trace =
        (s g : ℂ) * t g / Fintype.card X)
    (hcross : ∀ g h, g.1.val < h.1.val → Fintype.card X ∣ s g * t h) :
    ∃ c d r, Shape (paths hp a A x y) c d r ∧
      IsIntegral ℤ c ∧ p^(p*∑ g, d g) ∣ (Fintype.card X)^(Fintype.card X) ∧
      p*(∑ g, d g) ≤ (Fintype.card X)*(Fintype.card X).factorization p ∧
      (∀ ks : List ℕ, (∀ k ∈ ks, k < a) → ks.Pairwise (· < ·) → ∀ f,
        (Orth (shorter p a A x y ks f) ↔ ∀ g, g.1.val ∉ ks → d g = 0)) ∧
      (Fintype.card X < p^2 → ∃ ks : List ℕ, ks.length ≤ 1 ∧ (∀ k ∈ ks, k < a) ∧
        ks.Pairwise (· < ·) ∧ (∀ g, g.1.val ∉ ks → d g = 0) ∧
        ∀ f, Orth (shorter p a A x y ks f)) := by
  obtain ⟨c,d,r,hs,_,ht⟩ := M.factorization _ _ (by simpa using hbig) hchain
  obtain ⟨hc,hd,hb⟩ := total_bound hprime hm ha hint hu hs
  refine ⟨c,d,r,hs,hc,hd,hb,?_,?_⟩
  · exact fun ks hsub hord f =>
      (simultaneous hprime.one_lt hm ha hu hs ks hsub hord f).1
  · intro hsmall
    apply small_size hprime hm hsmall ha hint hu hs s t (fun g => r g (i g) (j g)) _ hcross
    intro g
    apply trace_cross hp.ne' hm
    have he := (ht g (i g) (j g)).symm.trans (htr g)
    rw [Fintype.card_fin] at he
    exact he

#print axioms Tower.reduction
end Fuglede.Digits

