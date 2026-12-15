import FugledeBlocksBudget
import FugledeHeight

/-! A gain of p−1 at each coupled layer, on both opposite trees. -/

namespace Fuglede.Blocks
open Finset Fuglede.Height Fuglede.Digits Fuglede.Cyclic

variable {X : Type*} [Fintype X] {p a N w : ℕ} {A B : X → ℕ}

theorem width_step (hp : p.Prime) (hw : ¬ p ∣ w) (k u : ℕ) (A : X → ℕ)
    (hall : ∀ i : Fin p, 0 < (fibre A (p^(k+1)) (u + p^k*(w*i.val))).card) :
    width A p k + (p-1) ≤ width A p (k+1) := by
  classical
  let T := univ.image (fun z => A z % p^(k+1))
  let f := fun n : ℕ => n % p^k
  let E := T.filter (fun n => f n = u % p^k)
  let g := fun i : Fin p => (u + p^k * (w*i.val)) % p^(k+1)
  have hT : T.image f = univ.image (fun z => A z % p^k) := by
    unfold T f
    rw [image_image]
    congr 1
    funext z
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ k))
  have hE : p ≤ E.card := by
    have hh : ∀ i : Fin p, g i ∈ E := by
      intro i
      obtain ⟨x,hx⟩ := card_pos.mp (hall i)
      have he : A x % p^(k+1) = g i := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ x,he⟩,?_⟩
      unfold g f
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ k)), Nat.add_mul_mod_self_left]
    have hi : Function.Injective g := by
      intro i j hij
      obtain ⟨x,hx⟩ := card_pos.mp (hall i)
      have he : A x % p^(k+1) = g i := (mem_filter.mp hx).2
      exact (residue_split p k w hp hw u (A x) (child_implies_parent he)).unique he (he.trans hij)
    have hc : univ.image g ⊆ E := image_subset_iff.mpr (fun i _ => hh i)
    have h := card_le_card hc
    rwa [card_image_of_injective _ hi, card_univ, Fintype.card_fin] at h
  have hsmall : (T.image f).card ≤ (T \ E).card + 1 := by
    have h : T.image f ⊆ insert (u % p^k) ((T \ E).image f) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      by_cases he : f x = u % p^k
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_image.mpr
          ⟨x, mem_sdiff.mpr ⟨hx,fun h' => he (mem_filter.mp h').2⟩,rfl⟩))
    exact ((card_le_card h).trans (card_insert_le _ _)).trans (Nat.add_le_add_right card_image_le _)
  have hsize : (T \ E).card + E.card = T.card := card_sdiff_add_card_eq_card (filter_subset ..)
  rw [hT] at hsmall
  change (univ.image (fun z => A z % p^k)).card + (p-1) ≤ T.card
  have hpos := hp.pos
  omega

namespace Reduction
variable [DecidableEq X] {hp : 0 < p} (R : Reduction hp a N w A B)

theorem widths (hp' : p.Prime) (hw : ¬ p ∣ w) (hm : Fintype.card X ≠ 0)
    (k : ℕ) (hk : k ∈ R.activeLevels) :
    width A p k + (p-1) ≤ width A p (k+1) ∧
    width B p (a-1-k) + (p-1) ≤ width B p (a-1-k+1) := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hk
  have hd : 0 < R.d g := (mem_filter.mp hg).2
  have hcount (i j : Fin p) : 0 < rowCount A g i ∧ 0 < columnCount w B g j := by
    have he := R.counts g i j
    have h : 0 < Fintype.card X * (p * R.r g i j + R.d g) :=
      Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.add_pos_right _ hd)
    rw [← he] at h
    split at h
    · have hprod := Nat.pos_of_mul_pos_left h
      exact ⟨Nat.pos_of_mul_pos_right hprod, Nat.pos_of_mul_pos_left hprod⟩
    · simp at h
  let z : Fin p := ⟨0,hp⟩
  constructor
  · apply width_step hp' hp'.not_dvd_one _ g.2.1.val
    intro i
    rw [one_mul]
    exact (hcount i z).1
  · apply width_step hp' hw _ (w*g.2.2.val)
    intro i
    have h := (hcount z i).2
    unfold columnCount opp at h
    rw [mul_add, mul_left_comm w (p^_)] at h
    exact h

theorem height_bound (hp' : p.Prime) (hn : 0 < N) (he : N = p^a*w) (hw : ¬ p ∣ w)
    (hA : ∀ i, A i < N) (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0)
    {d : ℕ} (hg : Gap (Fintype.card X) d) (hd : 0 < d) :
    (p-1) * R.activeLevels.card ≤ 2*(d-1) + (p-1) := by
  have hz : IsPrimitiveRoot (standard N) N := Complex.isPrimitiveRoot_exp _ hn.ne'
  have hsub : R.activeLevels ⊆ range a := by
    intro k hk
    obtain ⟨g,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr g.1.isLt
  exact double_height hp' hn hz (he ▸ dvd_mul_right _ _) hA hr (Equiv.refl X)
    hm R.activeLevels hsub hg hd (fun k hk => (R.widths hp' hw hm k hk).1)
    (fun k hk => (R.widths hp' hw hm k hk).2)

end Reduction

#print axioms width_step
#print axioms Reduction.widths
#print axioms Reduction.height_bound

end Fuglede.Blocks



