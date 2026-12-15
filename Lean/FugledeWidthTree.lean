import FugledeCyclic
import FugledeDigitsSplit

/-! A residue tree with counts taken modulo an auxiliary integer. -/

namespace Fuglede.Three
open Finset Fuglede.Cyclic Fuglede.Digits
open scoped Classical

variable {Y : Type*} [Fintype Y] {F : Y → ℕ} {p a r k : ℕ}

noncomputable def Good (F : Y → ℕ) (p a r : ℕ) :=
  (range a).filter (fun k => ∀ u v : ℕ, u % r^k = v % r^k →
    (fibre F (r^(k+1)) u).card ≡ (fibre F (r^(k+1)) v).card [MOD p])

theorem mem_good (hk : k < a) (h : ∀ u v : ℕ, u % r^k = v % r^k →
    (fibre F (r^(k+1)) u).card ≡ (fibre F (r^(k+1)) v).card [MOD p]) :
    k ∈ Good F p a r := mem_filter.mpr ⟨mem_range.mpr hk,h⟩

theorem tree_sum (hr : r.Prime) (F : Y → ℕ) (k u : ℕ) :
    (fibre F (r^k) u).card =
      ∑ i : Fin r, (fibre F (r^(k+1)) (u+r^k*i.val)).card := by
  unfold fibre
  simp only [card_filter]
  rw [sum_comm (s := (univ : Finset (Fin r)))]
  apply Fintype.sum_congr
  intro x
  by_cases h : F x % r^k = u % r^k
  · have he : ∃! i : Fin r, F x % r^(k+1) = (u+r^k*i.val) % r^(k+1) := by
      simpa only [one_mul] using residue_split r k 1 hr hr.not_dvd_one u (F x) h
    obtain ⟨i,hi,huni⟩ := he
    rw [if_pos h, Fintype.sum_eq_single i, if_pos hi]
    intro j hj
    rw [if_neg (fun he => hj (huni j he))]
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro i _
    rw [if_neg]
    intro he
    have ht := Nat.ModEq.of_dvd (Nat.pow_dvd_pow r (Nat.le_succ k)) he
    apply h
    simpa only [Nat.ModEq, Nat.add_mul_mod_self_left] using ht

theorem from_node (hr : r.Prime) (F : Y → ℕ) (k u : ℕ) (hk : k ≤ a)
    (hp : ¬ p ∣ (fibre F (r^k) u).card) :
    r^((Good F p a r).filter (fun i => k ≤ i)).card ≤ (fibre F (r^k) u).card := by
  induction hk using Nat.decreasingInduction generalizing u with
  | self =>
    have hz : (Good F p a r).filter (fun i => a ≤ i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (not_le.mpr (mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1)) (mem_filter.mp hi).2
    rw [hz, card_empty, pow_zero]
    exact Nat.pos_of_ne_zero (fun h => hp (h.symm ▸ dvd_zero _))
  | of_succ k hk ih =>
    let C (i : Fin r) := (fibre F (r^(k+1)) (u+r^k*i.val)).card
    have hsum : (fibre F (r^k) u).card = ∑ i, C i := tree_sum hr F k u
    have hex : ∃ i : Fin r, ¬ p ∣ C i := by
      by_contra! he
      exact hp (hsum ▸ dvd_sum (fun i _ => he i))
    obtain ⟨i,hi⟩ := hex
    let T := (Good F p a r).filter (fun j => k+1 ≤ j)
    rw [hsum]
    by_cases h : k ∈ Good F p a r
    · have ht : (Good F p a r).filter (fun j => k ≤ j) = insert k T := by
        ext j
        simp only [T, mem_filter, mem_insert]
        by_cases hj : j = k
        · subst j
          simp [h]
        · simp only [hj, false_or, show (k ≤ j) ↔ k+1 ≤ j from by omega]
      have hn : k ∉ T := by simp [T]
      rw [ht, card_insert_of_notMem hn, pow_succ']
      calc
        _ = ∑ _ : Fin r, r^T.card := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := by
          apply sum_le_sum
          intro j _
          apply ih (u+r^k*j.val)
          intro hd
          have he := (mem_filter.mp h).2 (u+r^k*i.val) (u+r^k*j.val)
            (by simp [Nat.add_mul_mod_self_left])
          exact hi (Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
    · have ht : (Good F p a r).filter (fun j => k ≤ j) = T := by
        ext j
        simp only [T, mem_filter]
        by_cases hj : j = k
        · subst j
          simp [h]
        · simp only [show (k ≤ j) ↔ k+1 ≤ j from by omega]
      rw [ht]
      exact (ih _ hi).trans (single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_univ i))

/-- A projected list of mass prime to p has at least r^k points if k
levels satisfy all sibling congruences. No injectivity is needed. -/
theorem good_bound (hr : r.Prime) (F : Y → ℕ) (hp : ¬ p ∣ Fintype.card Y) :
    r^(Good F p a r).card ≤ Fintype.card Y := by
  have h : (fibre F (r^0) 0).card = Fintype.card Y := by simp [fibre,Nat.mod_one]
  have he := from_node (p:=p) hr F 0 0 (Nat.zero_le a) (by rw [h]; exact hp)
  simpa only [Nat.zero_le, filter_true, h] using he

#print axioms good_bound

end Fuglede.Three




