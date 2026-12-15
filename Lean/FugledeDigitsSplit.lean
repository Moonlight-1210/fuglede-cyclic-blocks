import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

namespace Fuglede.Digits

theorem residue_split (p h w : ℕ) (hp : p.Prime) (hw : ¬ p ∣ w)
    (u x : ℕ) (hx : x % p^h = u % p^h) :
    ∃! i : Fin p, x % p^(h+1) = (u + p^h * (w*i.val)) % p^(h+1) := by
  let f : Fin p → Fin p := fun i => ⟨(u / p^h + w*i.val) % p, Nat.mod_lt _ hp.pos⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have he : u / p^h + w*i.val ≡ u / p^h + w*j.val [MOD p] := congrArg Fin.val hij
    have ht : i.val ≡ j.val [MOD p] := Nat.ModEq.cancel_left_of_coprime
      (hp.coprime_iff_not_dvd.mpr hw) (Nat.ModEq.add_left_cancel' _ he)
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using ht
  let b : Fin p := ⟨x / p^h % p, Nat.mod_lt _ hp.pos⟩
  have iff (i : Fin p) : x % p^(h+1) = (u + p^h * (w*i.val)) % p^(h+1) ↔ b = f i := by
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul (x := u + p^h * (w*i.val)),
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.pow_pos hp.pos),hx,
      Nat.add_left_cancel_iff, Nat.mul_right_inj (Nat.pow_pos hp.pos).ne',Fin.ext_iff]
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hinj b
  exact ⟨i,(iff i).mpr hi.symm,fun j hj => hinj (((iff j).mp hj).symm.trans hi.symm)⟩

#print axioms residue_split
end Fuglede.Digits

