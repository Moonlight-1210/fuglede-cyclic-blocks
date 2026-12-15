import FugledeHeight
import FugledeWidthBinary

/-!
# The two-sided height bound with separate integer parts

At each integral cut the occupied row and column labels fit in a
rectangle of area m with integer sides. There can be at most one crossing
between two sets of jumps controlled by the shorter side.
-/

namespace Fuglede.Width
open Finset Fuglede.Cyclic Fuglede.Height

def shortSide (m : ℕ) := ((range (m+1)).filter (fun t => t ∣ m ∧ t*t ≤ m)).sup id

theorem lower {m t : ℕ} (hm : m ≠ 0) (ht : t ∣ m) (hs : t*t ≤ m) : t ≤ shortSide m := by
  have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) ht
  exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega), ht, hs⟩)

theorem short_pos {m : ℕ} (hm : m ≠ 0) : 0 < shortSide m :=
  lower hm (one_dvd _) (by omega)

theorem short_exact {m : ℕ} (hm : m ≠ 0) :
    shortSide m ∣ m ∧ shortSide m * shortSide m ≤ m := by
  let S := (range (m+1)).filter (fun t => t ∣ m ∧ t*t ≤ m)
  have hs : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),one_dvd _,by omega⟩⟩
  have he : shortSide m = S.max' hs := by
    show S.sup id = S.max' hs
    exact le_antisymm (Finset.sup_le (fun i hi => le_max' S i hi)) (le_sup (f:=id) (max'_mem S hs))
  rw [he]
  exact (mem_filter.mp (max'_mem S hs)).2

theorem gap {m : ℕ} (hm : m ≠ 0) : Gap m (shortSide m) := by
  intro r s he
  rcases le_total r s with hr | hs
  · exact Or.inl (lower hm (he ▸ dvd_mul_right _ _) (by rw [he]; exact Nat.mul_le_mul_left _ hr))
  · exact Or.inr (lower hm (he ▸ dvd_mul_left _ _) (by rw [he]; exact Nat.mul_le_mul_right _ hs))

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {A : X → ℕ} {B : Y → ℕ} {p N a h l : ℕ} {ζ : ℂ}

/-- The same integral rectangle controls both sides and their product. -/
theorem cut (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hd : p^a ∣ N) (hA : ∀ z, A z < N) (hr : rows ζ A B)
    (e : X ≃ Y) (hm : Fintype.card X ≠ 0) (hcut : h+l ≤ a) :
    width A p h * width B p l ≤ Fintype.card X ∧
    ∃ r s : ℕ, Fintype.card X = r*s ∧ r ∣ Fintype.card X ∧ s ∣ Fintype.card X ∧
      width A p h ≤ r ∧ width B p l ≤ s ∧
      (r ≤ shortSide (Fintype.card X) ∨ s ≤ shortSide (Fintype.card X)) := by
  obtain ⟨r,s,he,ha,hb⟩ := rectangle hp hn hz hd hA hr e hm hcut
  exact ⟨(Nat.mul_le_mul ha hb).trans_eq he.symm,r,s,he,
    he ▸ dvd_mul_right _ _,he ▸ dvd_mul_left _ _,ha,hb,gap hm r s he⟩

/-- The row and column gains may differ. Both floors are taken before
adding, so no fractional remainder can pass from one tree to the other. -/
theorem count (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hd : p^a ∣ N) (hA : ∀ z, A z < N) (hr : rows ζ A B)
    (e : X ≃ Y) (hm : Fintype.card X ≠ 0) (S : Finset ℕ) (hs : S ⊆ range a)
    {d b c : ℕ} (hg : Gap (Fintype.card X) d) (hdp : 0 < d)
    (hb : 0 < b) (hc : 0 < c)
    (h1 : ∀ i ∈ S, width A p i + b ≤ width A p (i+1))
    (h2 : ∀ i ∈ S, width B p (a-1-i) + c ≤ width B p (a-1-i+1)) :
    S.card ≤ 1 + (d-1)/b + (d-1)/c := by
  let U := S.filter fun i => width A p (i+1) ≤ d
  let V := S.filter fun i => width B p (a-1-i+1) ≤ d
  let T := S \ (U ∪ V)
  have hu : U.card ≤ (d-1)/b := by
    rw [Nat.le_div_iff_mul_le hb,mul_comm]
    exact clamp_count _ (mono A p) a d U (Subset.trans (filter_subset ..) hs) b
      (positive A p 0 hm) hdp (fun i h => ⟨h1 i (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  have hv : V.card ≤ (d-1)/c := by
    let rev := fun i => a-1-i
    have hsub : V.image rev ⊆ range a := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have := mem_range.mp (hs (mem_filter.mp hi).1)
      unfold rev
      exact mem_range.mpr (by omega)
    have he : (V.image rev).card = V.card := by
      apply card_image_of_injOn
      intro i hi j hj he
      have := mem_range.mp (hs (mem_filter.mp hi).1)
      have := mem_range.mp (hs (mem_filter.mp hj).1)
      unfold rev at he
      omega
    rw [Nat.le_div_iff_mul_le hc,mul_comm,← he]
    apply clamp_count _ (mono B p) a d _ hsub c (positive B p 0 (Fintype.card_congr e ▸ hm)) hdp
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨h2 _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have ht : T.card ≤ 1 := by
    have hno : ∀ i ∈ T, ∀ j ∈ T, ¬ i < j := by
      intro i hi j hj hlt
      obtain ⟨hi',hui⟩ := mem_sdiff.mp hi
      obtain ⟨hj',hvj⟩ := mem_sdiff.mp hj
      have hjb := mem_range.mp (hs hj')
      obtain ⟨r,s,he,hr',hs'⟩ := rectangle hp hn hz hd hA hr e hm
        (show i+1+(a-1-j+1) ≤ a by omega)
      rcases hg _ _ he with h | h
      · exact hui (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi',hr'.trans h⟩)))
      · exact hvj (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj',hs'.trans h⟩)))
    exact card_le_one.mpr (fun i hi j hj =>
      le_antisymm (le_of_not_gt (hno j hj i hi)) (le_of_not_gt (hno i hi j hj)))
  have hsize := card_union_le U V
  have hsub : (U ∪ V) ⊆ S := union_subset (filter_subset ..) (filter_subset ..)
  have hsplit : T.card + (U ∪ V).card = S.card := card_sdiff_add_card_eq_card hsub
  omega

/-- Both sides gain at least p−1 occupied children. This includes every
position where a full sibling class occurs at each end. -/
theorem full_count (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hd : p^a ∣ N) (hA : ∀ z, A z < N) (hr : rows ζ A B)
    (e : X ≃ Y) (hm : Fintype.card X ≠ 0) (S : Finset ℕ) (hs : S ⊆ range a)
    (h1 : ∀ i ∈ S, width A p i + (p-1) ≤ width A p (i+1))
    (h2 : ∀ i ∈ S, width B p (a-1-i) + (p-1) ≤ width B p (a-1-i+1)) :
    S.card ≤ 1 + 2 * ((shortSide (Fintype.card X)-1)/(p-1)) := by
  have hb : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  rw [two_mul, ← add_assoc]
  exact count hp hn hz hd hA hr e hm S hs (gap hm) (short_pos hm) hb hb h1 h2

#print axioms cut
#print axioms count
#print axioms full_count

end Fuglede.Width


