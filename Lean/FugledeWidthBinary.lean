import FugledeHeight

/-! Counting and recognizing opposite binary branching positions. -/

namespace Fuglede.Binary
open Finset Fuglede.Height Fuglede.Cyclic

variable {X : Type*} [Fintype X] {p a N w : ℕ} {A B y : X → ℕ}

def both (p a : ℕ) (A B : X → ℕ) : Finset ℕ :=
  (range a).filter fun k => (width A p k < width A p (k+1)) ∧
    (width B p (a-1-k) < width B p (a-1-k+1))

theorem increase {k : ℕ} {i j : X}
    (ha : A i % p^k = A j % p^k) (ha' : A i % p^(k+1) ≠ A j % p^(k+1)) :
    width A p k < width A p (k+1) := by
  let T := univ.image (fun x => A x % p^(k+1))
  let f := fun x => x % p^k
  have he : T.image f = univ.image (fun x => A x % p^k) := by
    unfold T f
    rw [image_image]
    congr 1
    funext x
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ k))
  unfold width
  rw [← he]
  apply lt_of_le_of_ne card_image_le
  intro h
  have hinj : Set.InjOn f (T : Set ℕ) := card_image_iff.mp h
  have hd := Nat.pow_dvd_pow p (Nat.le_succ k)
  exact ha' (hinj (mem_image.mpr ⟨i,mem_univ i,rfl⟩) (mem_image.mpr ⟨j,mem_univ j,rfl⟩)
    (by unfold f; rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, ha]))

theorem mem_both (hp : p.Prime) (hw : ¬ p ∣ w)
    (hy : ∀ z, B z ≡ w*y z [MOD p^a]) {k : ℕ} (hk : k < a)
    {i j r s : X} (ha : A i % p^k = A j % p^k) (ha' : A i % p^(k+1) ≠ A j % p^(k+1))
    (hb : y r % p^(a-1-k) = y s % p^(a-1-k))
    (hb' : y r % p^(a-1-k+1) ≠ y s % p^(a-1-k+1)) :
    k ∈ both p a A B := by
  have hc (z : X) (l : ℕ) (hl : l ≤ a) : B z ≡ w*y z [MOD p^l] :=
    (hy z).of_dvd (Nat.pow_dvd_pow p hl)
  refine mem_filter.mpr ⟨mem_range.mpr hk,increase ha ha',increase (i:=r) (j:=s) ?_ ?_⟩
  · exact (hc r _ (by omega)).trans
      ((Nat.ModEq.mul_left w hb).trans (hc s _ (by omega)).symm)
  · intro he
    exact hb' (Nat.ModEq.cancel_left_of_coprime
      ((hp.coprime_iff_not_dvd.mpr hw).pow_left _)
      ((hc r _ (by omega)).symm.trans (Nat.ModEq.trans he (hc s _ (by omega)))))

variable [DecidableEq X] {ζ : ℂ}

/-- Any splitting at both ends, with no lower bound on the number
of occupied children. In particular this applies to the prime two. -/
theorem both_card (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hd : p^a ∣ N) (hA : ∀ z, A z < N) (hr : rows ζ A B)
    (hm : Fintype.card X ≠ 0) {d : ℕ} (hg : Gap (Fintype.card X) d) (hdp : 0 < d) :
    (both p a A B).card ≤ 1 + 2*(d-1) := by
  have h := double_height hp hn hz hd hA hr (Equiv.refl X) hm
    (both p a A B) (filter_subset ..) (b:=1) hg hdp
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  omega

#print axioms mem_both
#print axioms both_card

end Fuglede.Binary

