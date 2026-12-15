import FugledeWidthChain

/-! Two distinct successive side lengths give a proper divisibility constraint
on the widths counted to either side of the crossing. -/

namespace Fuglede.Width
open Fuglede.Height Fuglede.Cyclic Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] {A : X → ℕ} {B : Y → ℕ}
  {p h l a N : ℕ}

theorem first_side (A : X → ℕ) (p : ℕ) (hm : Fintype.card X ≠ 0) :
    side A p 0 = 1 := by
  have he : mass A p 0 = Fintype.card X := by
    apply Nat.dvd_antisymm (mass_total ..)
    apply Finset.dvd_gcd
    intro i _
    simp [fibre,Nat.mod_one]
  rw [side,he,Nat.div_self (Nat.pos_of_ne_zero hm)]

private theorem after_bound (B : Y → ℕ) (p a k s c : ℕ) (T : Finset ℕ)
    (hm : Fintype.card Y ≠ 0) (ht : T ⊆ range a)
    (hs : 0 < s) (hc : 0 < c) (hk : ∀ i ∈ T, k < i) (hv : width B p (a-1-k) ≤ s)
    (h2 : ∀ i ∈ T, width B p (a-1-i) + c ≤ width B p (a-1-i+1)) :
    T.card ≤ (s-1)/c := by
  let rev := fun i => a-1-i
  have hsub : T.image rev ⊆ range a := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp (ht hi)
    unfold rev
    exact mem_range.mpr (by omega)
  have he : (T.image rev).card = T.card := by
    apply card_image_of_injOn
    intro i hi j hj he
    have := mem_range.mp (ht hi)
    have := mem_range.mp (ht hj)
    unfold rev at he
    omega
  rw [Nat.le_div_iff_mul_le hc,mul_comm,← he]
  apply clamp_count _ (mono B p) a s _ hsub c (positive B p 0 hm) hs
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have := hk i hi
  have := mem_range.mp (ht hi)
  exact ⟨h2 _ hi,(mono B p (show rev i + 1 ≤ a-1-k by unfold rev; omega)).trans hv⟩

variable [DecidableEq X] [DecidableEq Y] {ζ : ℂ}

/-- At the first passage through the short side, the two preceding
side lengths multiply to a proper divisor of m. -/
theorem proper_count (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hd : p^a ∣ N) (hA : ∀ z, A z < N) (hr : rows ζ A B)
    (e : X ≃ Y) (hm : Fintype.card X ≠ 0) (S : Finset ℕ) (hs : S ⊆ range a)
    {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (h1 : ∀ i ∈ S, width A p i + b ≤ width A p (i+1))
    (h2 : ∀ i ∈ S, width B p (a-1-i) + c ≤ width B p (a-1-i+1)) :
    S.card ≤ (shortSide (Fintype.card X)-1)/b ∨
    ∃ r s, 0 < r ∧ 0 < s ∧ r ≤ shortSide (Fintype.card X) ∧ s ≤ shortSide (Fintype.card X) ∧
      r*s ∣ Fintype.card X ∧ r*s < Fintype.card X ∧ S.card ≤ 1 + (r-1)/b + (s-1)/c := by
  let d := shortSide (Fintype.card X)
  let T := (range a).filter fun i => d < side A p (i+1)
  have hd' : 0 < d := short_pos hm
  by_cases ht : T.Nonempty
  · right
    let k := T.min' ht
    have hx : k ∈ T := min'_mem T ht
    have hk := mem_range.mp (mem_filter.mp hx).1
    have hk1 : d < side A p (k+1) := (mem_filter.mp hx).2
    have hk0 : side A p k ≤ d := by
      by_cases hkz : k = 0
      · rw [hkz,first_side A p hm]
        exact hd'
      by_contra! h
      have h' : k-1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact h⟩
      exact (not_le.mpr (show k-1 < k by omega)) (min'_le T _ h')
    let r := side A p k
    let s := side B p (a-1-k)
    have hm' : Fintype.card Y ≠ 0 := Fintype.card_congr e ▸ hm
    have hr0 : 0 < r := (positive A p k hm).trans_le (width_le A p k hm)
    have hs0 : 0 < s := (positive B p _ hm').trans_le (width_le B p _ hm')
    have hprod : side A p (k+1) * s ∣ Fintype.card X :=
      chain_cut hp hn hz hd hA hr e hm (show k+1+(a-1-k) ≤ a by omega)
    have hs1 : s ≤ d := by
      obtain ⟨t,ht⟩ := hprod
      rw [mul_assoc] at ht
      have hg := (gap hm _ _ ht).resolve_left (not_le.mpr hk1)
      exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (ht ▸ Nat.pos_of_ne_zero hm))
        (dvd_mul_right _ _)).trans hg
    have hlt : r*s < Fintype.card X := (Nat.mul_lt_mul_of_pos_right
      (show r < side A p (k+1) from hk0.trans_lt hk1) hs0).trans_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hprod)
    refine ⟨r,s,hr0,hs0,hk0,hs1,dvd_trans
      (mul_dvd_mul_right (chain hp A k) s) hprod,hlt,?_⟩
    let U := S.filter fun i => i < k
    let V := S.filter fun i => k < i
    have hu : U.card ≤ (r-1)/b := by
      rw [Nat.le_div_iff_mul_le hb,mul_comm]
      apply clamp_count _ (mono A p) a r U (Subset.trans (filter_subset ..) hs) b
        (positive A p 0 hm) hr0
      intro i hi
      exact ⟨h1 _ (mem_filter.mp hi).1,(mono A p (show i+1 ≤ k from (mem_filter.mp hi).2)).trans
        (width_le A p k hm)⟩
    have hv : V.card ≤ (s-1)/c := after_bound B p a k s c V hm'
      (Subset.trans (filter_subset ..) hs) hs0 hc (fun _ hi => (mem_filter.mp hi).2)
      (width_le B p _ hm') (fun _ hi => h2 _ (mem_filter.mp hi).1)
    have hsub : S ⊆ insert k (U ∪ V) := by
      intro i hi
      rcases lt_trichotomy i k with h|h|h
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
    have := card_le_card hsub
    have := card_insert_le k (U ∪ V)
    have := card_union_le U V
    omega
  · left
    rw [Nat.le_div_iff_mul_le hb,mul_comm]
    apply clamp_count _ (mono A p) a d S hs b (positive A p 0 hm) hd'
    intro i hi
    have hh : side A p (i+1) ≤ d := le_of_not_gt
      (fun h => ht ⟨i,mem_filter.mpr ⟨hs hi,h⟩⟩)
    exact ⟨h1 _ hi,(width_le A p _ hm).trans hh⟩

#print axioms proper_count





private theorem prime_lower {t r : ℕ} (ht : t.Prime) (hr : 1 < r) (hd : r ∣ t^2) :
    t ≤ r := by
  obtain ⟨q,hq,hqr⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hr)
  have hqt := hq.dvd_of_dvd_pow (dvd_trans hqr hd)
  rw [← (Nat.prime_dvd_prime_iff_eq hq ht).mp hqt]
  exact Nat.le_of_dvd (by omega) hqr

/-- For a list of prime square length, at most one of the two preceding
widths can exceed one. -/
theorem square_count (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hd : p^a ∣ N) (hA : ∀ z, A z < N) (hr : rows ζ A B)
    (e : X ≃ Y) (S : Finset ℕ) (hs : S ⊆ range a)
    {b t : ℕ} (hb : 0 < b) (ht : t.Prime) (hm : Fintype.card X = t^2)
    (h1 : ∀ i ∈ S, width A p i + b ≤ width A p (i+1))
    (h2 : ∀ i ∈ S, width B p (a-1-i) + b ≤ width B p (a-1-i+1)) :
    S.card ≤ 1 + (t-1)/b := by
  have hm0 : Fintype.card X ≠ 0 := by rw [hm]; exact pow_ne_zero 2 ht.ne_zero
  have hs' := (short_exact hm0).2
  rw [hm,pow_two] at hs'
  have hle : shortSide (Fintype.card X) ≤ t := by
    rw [hm,pow_two]
    by_contra! h
    exact (not_lt_of_ge hs') (Nat.mul_self_lt_mul_self h)
  rcases proper_count hp hn hz hd hA hr e hm0 S hs hb hb h1 h2 with h|⟨r,s,_,_,hr',hs'',hd',hlt,h⟩
  · exact h.trans ((Nat.div_le_div_right (Nat.sub_le_sub_right hle 1)).trans (Nat.le_add_left _ _))
  have hu : (r-1)/b ≤ (t-1)/b := Nat.div_le_div_right (Nat.sub_le_sub_right (hr'.trans hle) 1)
  have hv : (s-1)/b ≤ (t-1)/b := Nat.div_le_div_right (Nat.sub_le_sub_right (hs''.trans hle) 1)
  rw [hm] at hd' hlt
  by_cases hr1 : 1 < r
  · by_cases hs1 : 1 < s
    · have hx := prime_lower ht hr1 (dvd_trans (dvd_mul_right ..) hd')
      have hy := prime_lower ht hs1 (dvd_trans (dvd_mul_left ..) hd')
      rw [pow_two] at hlt
      exact False.elim ((not_le_of_gt hlt) (Nat.mul_le_mul hx hy))
    · rw [Nat.sub_eq_zero_of_le (by omega : s ≤ 1),Nat.zero_div] at h
      omega
  · rw [Nat.sub_eq_zero_of_le (by omega : r ≤ 1),Nat.zero_div] at h
    omega

#print axioms square_count
end Fuglede.Width


