import FugledeDigitsCM
import Mathlib.Data.Finset.Sort

namespace Fuglede.Binary

open Fuglede.Digits Finset

theorem enumerate (S : Finset ℕ) :
    ∃ L : ℕ → ℕ, StrictMono L ∧ ∀ k, k ∈ positions L S.card ↔ k ∈ S := by
  let L (i : ℕ) := if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else S.sup id + i + 1
  refine ⟨L, ?_, ?_⟩
  · intro i j hij
    unfold L
    by_cases hi : i < S.card
    · rw [dif_pos hi]
      by_cases hj : j < S.card
      · rw [dif_pos hj]
        exact (S.orderEmbOfFin rfl).strictMono hij
      · rw [dif_neg hj]
        have h : S.orderEmbOfFin rfl ⟨i,hi⟩ ≤ S.sup id :=
          le_sup (f := id) (S.orderEmbOfFin_mem rfl ⟨i,hi⟩)
        omega
    · rw [dif_neg hi, dif_neg (by omega : ¬ j < S.card)]
      omega
  · intro k
    rw [positions, List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h := List.mem_range.mp hi
      rw [show L i = _ from dif_pos h]
      exact S.orderEmbOfFin_mem rfl _
    · intro h
      obtain ⟨i,hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨k,h⟩
      refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
      unfold L
      rw [dif_pos i.isLt]
      exact congrArg Subtype.val hi

#print axioms enumerate

end Fuglede.Binary

