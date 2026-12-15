import FugledeBlocksTheorem

/-! Combining the ordered valuation constraint with the total energy. -/

namespace Fuglede.Blocks
open Finset Fuglede.Digits

variable {G : Type*} [Fintype G] {p m : ℕ}

theorem combined {d level a b r : G → ℕ}
    (hp : p.Prime) (hm : m ≠ 0)
    (hloc : ∀ g, p * (a g * b g) = m * (p * r g + d g))
    (hcross : ∀ g h, level g < level h → m ∣ a g * b h)
    (hb : p * (∑ g, d g) ≤ m * m.factorization p) :
    p^2 * ((univ.filter (fun g => 0 < d g)).image level).card ≤
      m*m.factorization p + p*(p-1)*m.factorization p := by
  classical
  let V := univ.filter (fun g => ¬ p ∣ d g)
  let T := univ.filter (fun g => 0 < d g ∧ p ∣ d g)
  have hv : (V.image level).card ≤ m.factorization p :=
    visible_count hp hm hloc hcross V (fun _ h => (mem_filter.mp h).2)
  have hv1 : (V.image level).card ≤ ∑ g ∈ V, d g := by
    apply card_image_le.trans
    calc
      _ = ∑ _g ∈ V, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro g hg
        exact Nat.pos_of_ne_zero (fun h => (mem_filter.mp hg).2 (h.symm ▸ dvd_zero _))
  have ht1 : p * (T.image level).card ≤ ∑ g ∈ T, d g := by
    apply (Nat.mul_le_mul_left p card_image_le).trans
    calc
      _ = ∑ _g ∈ T, p := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun _ h =>
        Nat.le_of_dvd (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
  have ht : Disjoint V T := disjoint_left.mpr fun _ hv ht =>
    (mem_filter.mp hv).2 (mem_filter.mp ht).2.2
  have cost : (V.image level).card + p * (T.image level).card ≤ ∑ g, d g := by
    apply (Nat.add_le_add hv1 ht1).trans
    rw [← sum_union ht]
    exact sum_le_sum_of_subset (subset_univ _)
  have count : ((univ.filter (fun g => 0 < d g)).image level).card ≤
      (V.image level).card + (T.image level).card := by
    apply le_trans _ (card_union_le _ _)
    rw [← image_union]
    apply card_le_card
    apply image_mono
    intro g hg
    by_cases h : p ∣ d g
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2, h⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩))
  have e : p * ((V.image level).card + (T.image level).card) =
      ((V.image level).card + p * (T.image level).card) + (p-1)*(V.image level).card := by
    rw [mul_add, Nat.sub_mul, one_mul]
    have he := Nat.le_mul_of_pos_left (V.image level).card hp.pos
    omega
  rw [pow_two, mul_assoc]
  apply (Nat.mul_le_mul_left p (Nat.mul_le_mul_left p count)).trans
  rw [e, mul_add, ← mul_assoc p (p-1)]
  exact Nat.add_le_add ((Nat.mul_le_mul_left p cost).trans hb) (Nat.mul_le_mul_left _ hv)

namespace Reduction
variable {X : Type*} [Fintype X] [DecidableEq X]
  {a N w : ℕ} {A B : X → ℕ} {hp : 0 < p} (R : Reduction hp a N w A B)

def activeLevels : Finset ℕ :=
  (univ.filter (fun g => 0 < R.d g)).image (fun g => g.1.val)

theorem budget (hp' : p.Prime) (hm : Fintype.card X ≠ 0) :
    p^2 * R.activeLevels.card ≤
      Fintype.card X * (Fintype.card X).factorization p +
      p * (p-1) * (Fintype.card X).factorization p := by
  let i : Fin p := ⟨0,hp⟩
  exact combined (level := fun g : Parent p a => g.1.val)
    (a := fun g => if valid g then rowCount A g i else 0)
    (b := fun g => columnCount w B g i) (r := fun g => R.r g i i) hp' hm
    (fun g => R.counts g i i) (fun g t h => R.crossed g t h i i) R.bound

end Reduction

#print axioms combined
#print axioms Reduction.budget

end Fuglede.Blocks

