import FugledeCyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic

/-! Opposite widths and the divisor gap. The estimate includes binary cuts. -/
namespace Fuglede.Height
open Cyclic Finset

variable {I J : Type*} [Fintype I] [Fintype J]
variable {A : I → ℕ} {B : J → ℕ} {p N a h l : ℕ}

def width (A : I → ℕ) (p k : ℕ) : ℕ :=
  (univ.image (fun i => A i % p^k)).card

theorem mono (A : I → ℕ) (p : ℕ) : Monotone (width A p) := by
  intro k l h
  unfold width
  have he : (fun i => A i % p^k) =
      (fun z => z % p^k) ∘ (fun i => A i % p^l) := by
    funext i
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p h)).symm
  rw [he,← image_image]
  exact card_image_le

theorem positive (A : I → ℕ) (p k : ℕ) (hm : Fintype.card I ≠ 0) :
    0 < width A p k := by
  have : Nonempty I := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hm)
  exact card_pos.mpr (univ_nonempty.image _)

theorem light (A : I → ℕ) (p k : ℕ) (hm : Fintype.card I ≠ 0) :
    ∃ u, 0 < (fibre A (p^k) u).card ∧
      width A p k * (fibre A (p^k) u).card ≤ Fintype.card I := by
  let f (i : I) := A i % p^k
  have hs : (univ.image f).Nonempty := card_pos.mp (positive A p k hm)
  obtain ⟨u,hu,he⟩ := exists_min_image _ (fun z => (univ.filter (fun i => f i = z)).card) hs
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  have ht : fibre A (p^k) (A z) = univ.filter (fun i => f i = f z) := rfl
  refine ⟨A z,card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩,?_⟩
  rw [ht,← card_univ,card_eq_sum_card_image f univ]
  calc
    _ = ∑ _ ∈ univ.image f, (univ.filter (fun i => f i = f z)).card := by
      rw [sum_const,smul_eq_mul]; rfl
    _ ≤ _ := sum_le_sum he

variable [DecidableEq I] [DecidableEq J] {ζ : ℂ}

/-- Every integral cut admits a rectangle of integer side lengths
of area exactly m containing its occupied grid. -/
theorem rectangle (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hd : p^a ∣ N) (hA : ∀ z, A z < N) (hr : rows ζ A B)
    (e : I ≃ J) (hm : Fintype.card I ≠ 0) (hcut : h+l ≤ a) :
    ∃ r s : ℕ, Fintype.card I = r*s ∧ width A p h ≤ r ∧ width B p l ≤ s := by
  have hm' := Fintype.card_congr e
  obtain ⟨u,hu,ha⟩ := light A p h hm
  obtain ⟨v,hv,hb⟩ := light B p l (hm' ▸ hm)
  have hh : p^h*p^l ∣ N := by rw [← pow_add]; exact dvd_trans (Nat.pow_dvd_pow p hcut) hd
  obtain ⟨D,hD⟩ := hh
  have hN : N = (p^h*D)*p^l := by rw [hD,mul_right_comm]
  have hc := spectral_crossed hn hz hA hr e hm hp hN (dvd_mul_right (p^h) D) u v
  obtain ⟨s,r,hs,hr',he⟩ := exists_dvd_and_dvd_of_dvd_mul hc
  have hm0 := Nat.pos_of_ne_zero hm
  rw [← hm',he] at hb
  rw [he] at hm0 ha
  refine ⟨r,s,he.trans (mul_comm _ _),?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_mul_pos_right hm0)
    rw [mul_comm r s]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hu hs)) ha
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_mul_pos_left hm0)
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hv hr')) hb

#print axioms rectangle

/-- d may be chosen as the largest divisor of m not exceeding √m. -/
def Gap (m d : ℕ) : Prop := ∀ r s : ℕ, m = r*s → r ≤ d ∨ s ≤ d

omit [DecidableEq I] [DecidableEq J] in
theorem clamp_count (f : ℕ → ℕ) (hf : Monotone f) (a d : ℕ) (S : Finset ℕ)
    (hs : S ⊆ range a) (b : ℕ) (h0 : 0 < f 0) (hd : 0 < d)
    (h : ∀ i ∈ S, f i + b ≤ f (i+1) ∧ f (i+1) ≤ d) :
    b*S.card ≤ d-1 := by
  let w (i : ℕ) := min d (f i)
  let t (i : ℕ) := w (i+1) - w i
  have ht (n : ℕ) : ∑ i ∈ range n, t i = w n - w 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      have hmono : Monotone w := monotone_const.min hf
      have h1 := hmono (Nat.zero_le n)
      have h2 : w n ≤ w (n+1) := hmono (Nat.le_succ n)
      unfold t
      omega
  calc
    b*S.card = ∑ _ ∈ S, b := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ S, t i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨h1,h2⟩ := h i hi
      unfold t w
      omega
    _ ≤ ∑ i ∈ range a, t i := sum_le_sum_of_subset hs
    _ ≤ _ := by rw [ht]; unfold w; omega

/-- A level is counted if both trees, in opposite order, gain at least b
occupied children there. The gain b can be one at binary digits. -/
theorem double_height (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hd : p^a ∣ N) (hA : ∀ z, A z < N) (hr : rows ζ A B)
    (e : I ≃ J) (hm : Fintype.card I ≠ 0) (S : Finset ℕ)
    (hs : S ⊆ range a) {d b : ℕ} (hg : Gap (Fintype.card I) d) (hdp : 0 < d)
    (ha : ∀ i ∈ S, width A p i + b ≤ width A p (i+1))
    (hb : ∀ i ∈ S, width B p (a-1-i) + b ≤ width B p (a-1-i+1)) :
    b*S.card ≤ 2*(d-1)+b := by
  let X := S.filter fun i => width A p (i+1) ≤ d
  let Y := S.filter fun i => width B p (a-1-i+1) ≤ d
  let Z := S \ (X ∪ Y)
  have hx := clamp_count _ (mono A p) a d X (Subset.trans (filter_subset ..) hs) b
    (positive A p 0 hm) hdp (fun i hi => ⟨ha i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  have hy : b*Y.card ≤ d-1 := by
    let rev := fun i => a-1-i
    have hsub : Y.image rev ⊆ range a := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have := mem_range.mp (hs (mem_filter.mp hi).1)
      unfold rev
      exact mem_range.mpr (by omega)
    have he : (Y.image rev).card = Y.card := by
      apply card_image_of_injOn
      intro i hi j hj he
      have := mem_range.mp (hs (mem_filter.mp hi).1)
      have := mem_range.mp (hs (mem_filter.mp hj).1)
      unfold rev at he
      omega
    rw [← he]
    apply clamp_count _ (mono B p) a d _ hsub b (positive B p 0 (Fintype.card_congr e ▸ hm)) hdp
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨hb _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hzsmall : Z.card ≤ 1 := by
    have hnlt : ∀ i ∈ Z, ∀ j ∈ Z, ¬ i < j := by
      intro i hi j hj hlt
      obtain ⟨hi',hxi⟩ := mem_sdiff.mp hi
      obtain ⟨hj',hyj⟩ := mem_sdiff.mp hj
      have hjb := mem_range.mp (hs hj')
      obtain ⟨r,s,he',hr',hs'⟩ := rectangle hp hn hz hd hA hr e hm
        (show i+1+(a-1-j+1) ≤ a by omega)
      rcases hg _ _ he' with h | h
      · exact hxi (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi',hr'.trans h⟩)))
      · exact hyj (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj',hs'.trans h⟩)))
    exact card_le_one.mpr (fun i hi j hj =>
      le_antisymm (le_of_not_gt (hnlt j hj i hi)) (le_of_not_gt (hnlt i hi j hj)))
  have hsize : S.card ≤ X.card + Y.card + 1 := by
    have h1 := card_union_le X Y
    have h2 : (X ∪ Y) ⊆ S := union_subset (filter_subset ..) (filter_subset ..)
    have h3 : Z.card + (X ∪ Y).card = S.card := card_sdiff_add_card_eq_card h2
    omega
  have h4 := Nat.mul_le_mul_left b hsize
  rw [mul_add,mul_add,mul_one] at h4
  omega

#print axioms double_height
end Fuglede.Height
