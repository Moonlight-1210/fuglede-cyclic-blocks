import FugledeDigitsMasks

namespace Fuglede.Digits
open Finset

/-!
Visible parents are those with p not dividing d. At a visible crossing the
p-valuations of the two child counts add to precisely v_p(m)-1.
-/

theorem visible_pair {p m a b d r : ℕ}
    (hp : p.Prime) (hm : m ≠ 0) (hd : ¬ p ∣ d)
    (he : p * (a * b) = m * (p * r + d)) :
    a ≠ 0 ∧ b ≠ 0 ∧
      1 + a.factorization p + b.factorization p = m.factorization p := by
  have ht : ¬ p ∣ p*r+d := fun h => hd ((Nat.dvd_add_right (dvd_mul_right p r)).mp h)
  have ht' : p*r+d ≠ 0 := fun h => ht (h.symm ▸ dvd_zero _)
  have hab : a*b ≠ 0 := right_ne_zero_of_mul (he.symm ▸ mul_ne_zero hm ht' : p*(a*b) ≠ 0)
  have ha := left_ne_zero_of_mul hab
  have hb := right_ne_zero_of_mul hab
  refine ⟨ha, hb, ?_⟩
  have h := congrArg (fun x : ℕ => x.factorization p) he
  simpa only [Nat.factorization_mul hp.ne_zero hab, Nat.factorization_mul ha hb,
    Nat.factorization_mul hm ht', Finsupp.add_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd ht, add_zero, add_assoc] using h

variable {G : Type*} {p m : ℕ} {level a b d r : G → ℕ}

/-- Strictly ordered opposing valuations for any two visible levels. -/
theorem visible_order (hp : p.Prime) (hm : m ≠ 0)
    (hloc : ∀ g, p * (a g * b g) = m * (p * r g + d g))
    (hcross : ∀ g h, level g < level h → m ∣ a g * b h)
    {g h : G} (hg : ¬ p ∣ d g) (hh : ¬ p ∣ d h) (hlt : level g < level h) :
    (a h).factorization p < (a g).factorization p ∧
    (b g).factorization p < (b h).factorization p := by
  obtain ⟨ha,_,hg'⟩ := visible_pair hp hm hg (hloc g)
  obtain ⟨_,hb,hh'⟩ := visible_pair hp hm hh (hloc h)
  have he := ((Nat.factorization_le_iff_dvd hm (mul_ne_zero ha hb)).mpr (hcross g h hlt)) p
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply] at he
  omega

/-- The count is on levels, not parents. No restriction on the size of m. -/
theorem visible_count (hp : p.Prime) (hm : m ≠ 0)
    (hloc : ∀ g, p * (a g * b g) = m * (p * r g + d g))
    (hcross : ∀ g h, level g < level h → m ∣ a g * b h)
    (S : Finset G) (hs : ∀ g ∈ S, ¬ p ∣ d g) :
    (S.image level).card ≤ m.factorization p := by
  classical
  by_cases h : Nonempty G
  · obtain ⟨g₀⟩ := h
    have hex : ∀ k, ∃ g, k ∈ S.image level → g ∈ S ∧ level g = k := by
      intro k
      by_cases hk : k ∈ S.image level
      · obtain ⟨g,hg,hg'⟩ := mem_image.mp hk
        exact ⟨g,fun _ => ⟨hg,hg'⟩⟩
      exact ⟨g₀,fun h' => (hk h').elim⟩
    choose f hf using hex
    let w (k : ℕ) := (a (f k)).factorization p
    have hanti : ∀ k ∈ S.image level, ∀ l ∈ S.image level, k < l → w l < w k := by
      intro k hk l hl hkl
      exact (visible_order hp hm hloc hcross (hs _ (hf k hk).1) (hs _ (hf l hl).1)
        (by rw [(hf k hk).2, (hf l hl).2]; exact hkl)).1
    rw [← card_range (m.factorization p)]
    apply card_le_card_of_injOn w
    · intro k hk
      have he := (visible_pair hp hm (hs _ (hf k hk).1) (hloc (f k))).2.2
      apply mem_range.mpr
      unfold w
      omega
    · intro k hk l hl he
      exact le_antisymm
        (le_of_not_gt (fun h' => (hanti l hl k hk h').ne he))
        (le_of_not_gt (fun h' => (hanti k hk l hl h').ne he.symm))
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun g _ => h ⟨g⟩
    simp [he]

/-- Positive multiples of p cost at least p² in the global bound. -/
theorem invisible_cost [Fintype G]
    (hb : p * (∑ g, d g) ≤ m * m.factorization p)
    (S : Finset G) (hs : ∀ g ∈ S, 0 < d g ∧ p ∣ d g) :
    p^2 * (S.image level).card ≤ m*m.factorization p := by
  have he : p * S.card ≤ ∑ g, d g := by
    calc
      _ = ∑ _g ∈ S, p := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ g ∈ S, d g :=
        sum_le_sum (fun g hg => Nat.le_of_dvd (hs g hg).1 (hs g hg).2)
      _ ≤ ∑ g, d g := sum_le_sum_of_subset (subset_univ S)
  rw [pow_two, mul_assoc]
  exact le_trans (Nat.mul_le_mul_left p
    (le_trans (Nat.mul_le_mul_left p card_image_le) he)) hb

#print axioms visible_pair
#print axioms visible_order
#print axioms visible_count
#print axioms invisible_cost
end Fuglede.Digits

