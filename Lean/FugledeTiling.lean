import FugledeGlobal

/-! Fourier criterion for labelled sumsets, including the multiplicities. -/
namespace Fuglede.Global
open Finset Cyclic Digits
variable {I J : Type*} [Fintype I] [Fintype J] {N : ℕ} [NeZero N]

theorem all_residues (A : I → ℕ) (hm : Fintype.card I = N)
    (h : ∀ t : ℕ, 0 < t → t < N → ∑ i, (standard N ^ t)^A i = 0) :
    Function.Bijective (fun i => (A i : ZMod N)) := by
  rw [Fintype.bijective_iff_surjective_and_card,ZMod.card]
  refine ⟨?_,hm⟩
  intro y
  have hn : 0 < N := NeZero.pos _
  by_contra hno
  have hnil : univ.filter (fun i => A i % N = y.val % N) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply hno
    exact ⟨i,ZMod.val_injective _ (by
      rw [ZMod.val_natCast]
      exact (mem_filter.mp hi).2.trans (Nat.mod_eq_of_lt y.val_lt))⟩
  have hz : IsPrimitiveRoot (standard N) N := Complex.isPrimitiveRoot_exp _ hn.ne'
  have he := filter_fourier hn hz A (fun _ => 1) y.val
  rw [hnil,sum_empty,mul_zero,sum_eq_single 0] at he
  · have hne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm ▸ hn.ne')
    simp only [pow_zero,one_pow,div_one,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
    exact hne he.symm
  · intro t ht ht'
    simp only [one_mul,h t (Nat.pos_of_ne_zero ht') (mem_range.mp ht),zero_div]
  · exact fun hnot => (hnot (mem_range.mpr hn)).elim

theorem tile_of_cover (A : I → ℕ) (C : J → ℕ)
    (hm : Fintype.card I * Fintype.card J = N)
    (h : ∀ t : ℕ, 0 < t → t < N → (∑ i, (standard N ^ t)^A i = 0) ∨
       (∑ j, (standard N ^ t)^C j = 0)) :
    Tiles (fun i => (A i : ZMod N)) (Set.range (fun j => (C j : ZMod N))) := by
  have hb : Function.Bijective (fun x : I × J => ((A x.1 + C x.2 : ℕ) : ZMod N)) := by
    apply all_residues _ ((Fintype.card_prod ..).trans hm)
    intro t ht ht'
    simp only [Fintype.sum_prod_type,pow_add,← mul_sum,← sum_mul]
    exact mul_eq_zero.mpr (h t ht ht')
  intro g
  obtain ⟨⟨i,j⟩,he⟩ := hb.2 g
  simp only [Nat.cast_add] at he
  refine ⟨i,⟨j,by simp [← he]⟩,?_⟩
  rintro i' ⟨j',hj'⟩
  apply congrArg Prod.fst (hb.1 (a₁:=(i',j')) (a₂:=(i,j)) ?_)
  simp only [Nat.cast_add,hj',add_sub_cancel,he]

theorem order_data {t : ℕ} (ht : 0 < t) (hlt : t < N) :
    let z := standard N ^ t
    orderOf z ∣ N ∧ IsPrimitiveRoot z (orderOf z) ∧ 1 < orderOf z := by
  have hn : 0 < N := NeZero.pos _
  have hz : IsPrimitiveRoot (standard N) N := Complex.isPrimitiveRoot_exp _ hn.ne'
  have hd : orderOf (standard N ^ t) ∣ N := orderOf_dvd_of_pow_eq_one
    (by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow])
  refine ⟨hd,IsPrimitiveRoot.orderOf _,?_⟩
  have hp := Nat.pos_of_dvd_of_pos hd hn
  by_contra! hle
  have he := orderOf_eq_one_iff.mp (Nat.le_antisymm hle hp)
  exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd ht ((hz.pow_eq_one_iff_dvd _).mp he))

#print axioms tile_of_cover
#print axioms order_data
end Fuglede.Global
