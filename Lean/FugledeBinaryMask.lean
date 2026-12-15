import FugledeDigitsInput

/-! An arbitrary radix, including two.  The four entries of the relative
mask form a rank-one rectangle on every relevant restricted row sum. -/

noncomputable section
namespace Fuglede.Binary
open Matrix Finset Fuglede.Digits Fuglede.Blocks
open scoped ComplexConjugate
variable {p a : ℕ}

theorem separated (hp : 0 < p) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (g : Parent p a)
    (hk : g.1.val ∈ ks) :
    ∃ α β : Fin p → ℂ, ∀ i j, selected p a f ks g i j =
      α i * β j * fourierMask (root p 1) i j := by
  induction ks with
  | nil => simp at hk
  | cons k ks ih =>
    rw [selected]
    split
    · let t := f k g.2.1.val
      let v := rpack p (fun l => digit p (opp a l) g.2.2.val) ks
      refine ⟨fun i => root p (ks.length+1)^(((i.val + t)%p)*v),
        fun j => root p 1 ^ (t*j.val),?_⟩
      intro i j
      have hz : root p 1 ^ p = 1 := by simpa using (root_primitive hp 1).pow_eq_one
      have he : root p 1 ^ (((i.val+t)%p)*j.val) =
          root p 1 ^ (i.val*j.val) * root p 1 ^ (t*j.val) := by
        rw [pow_mul, ← pow_eq_pow_mod _ hz, ← pow_mul, add_mul, pow_add]
      change root p (ks.length+1) ^ (((i.val + t)%p)*(p^ks.length*j.val + v)) = _
      rw [mul_add,pow_add,mul_left_comm _ (p^ks.length), pow_mul _ (p^ks.length),
        Nat.add_comm ks.length 1,root_lower hp,he]
      unfold fourierMask
      ring
    next hn => exact ih ((List.mem_cons.mp hk).resolve_left hn)

def change (hp : 0 < p) (a : ℕ) (f : ℕ → ℕ → ℕ) (ks : List ℕ)
    (x y : ℕ) (k : Fin a) : ℂ :=
  pickedEntry hp a x y f ks k / pickedEntry hp a x y (fun _ _ => 0) (List.range a) k

def factor (hp : 0 < p) (a : ℕ) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (x y : ℕ) : ℂ :=
  ∏ k : Fin a, change hp a f ks x y k

theorem pick_unit (hp : 0 < p) (a x y : ℕ) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (k : Fin a) :
    pickedEntry hp a x y f ks k * conj (pickedEntry hp a x y f ks k) = 1 :=
  selected_flat hp _ _ _ _ _

theorem factor_unit (hp : 0 < p) (a : ℕ) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (x y : ℕ) :
    factor hp a f ks x y * conj (factor hp a f ks x y) = 1 := by
  unfold factor
  rw [map_prod,← prod_mul_distrib]
  apply prod_eq_one
  intro k _
  rw [change,map_div₀,div_mul_div_comm,pick_unit,pick_unit,div_one]

theorem factor_ne (hp : 0 < p) (a : ℕ) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (x y : ℕ) :
    factor hp a f ks x y ≠ 0 := by
  intro he
  have h := factor_unit hp a f ks x y
  rw [he,zero_mul] at h
  exact zero_ne_one h

private theorem same_digit {k x t : ℕ} (h : x % p^(k+1) = t % p^(k+1)) :
    digit p k x = digit p k t := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self t,← pow_succ,h]

theorem same_row (hp : 0 < p) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (x t y : ℕ) (k : Fin a)
    (h : x % p^(k.val+1) = t % p^(k.val+1)) :
    change hp a f ks x y k = change hp a f ks t y k := by
  have he : parent hp a x y k = parent hp a t y k :=
    Prod.ext rfl (Prod.ext (Fin.ext (Nat.ModEq.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ _)) h)) rfl)
  have hc : child hp a x y k.val = child hp a t y k.val :=
    Prod.ext (Fin.ext (same_digit h)) rfl
  simp only [change,pickedEntry,he,hc]

theorem same_col (hp : 0 < p) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (x y u : ℕ) (k : Fin a)
    (h : y % p^(opp a k.val+1) = u % p^(opp a k.val+1)) :
    change hp a f ks x y k = change hp a f ks x u k := by
  have he : parent hp a x y k = parent hp a x u k :=
    Prod.ext rfl (Prod.ext rfl (Fin.ext (Nat.ModEq.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ _)) h)))
  have hc : child hp a x y k.val = child hp a x u k.val :=
    Prod.ext rfl (Fin.ext (same_digit h))
  simp only [change,pickedEntry,he,hc]

private theorem cross_keep (hp : 0 < p) (f : ℕ → ℕ → ℕ) (ks : List ℕ)
    (x t y u : ℕ) (k : Fin a) (hk : k.val ∈ ks)
    (hx : x % p^k.val = t % p^k.val)
    (hy : y % p^opp a k.val = u % p^opp a k.val) :
    change hp a f ks x y k * change hp a f ks t u k =
      change hp a f ks x u k * change hp a f ks t y k := by
  let g := parent hp a x y k
  have htu : parent hp a t u k = g :=
    Prod.ext rfl (Prod.ext (Fin.ext hx.symm) (Fin.ext hy.symm))
  have hxu : parent hp a x u k = g := Prod.ext rfl (Prod.ext rfl (Fin.ext hy.symm))
  have hty : parent hp a t y k = g := Prod.ext rfl (Prod.ext (Fin.ext hx.symm) rfl)
  have hxy : parent hp a x y k = g := rfl
  obtain ⟨α,β,h1⟩ := separated hp f ks g hk
  obtain ⟨γ,δ,h2⟩ := separated hp (fun _ _ => 0) (List.range a) g (List.mem_range.mpr k.isLt)
  have hr (i j : Fin p) : selected p a f ks g i j /
      selected p a (fun _ _ => 0) (List.range a) g i j = α i / γ i * (β j / δ j) := by
    have hn : fourierMask (root p 1) i j ≠ 0 :=
      pow_ne_zero _ ((root_primitive hp 1).ne_zero (pow_ne_zero _ hp.ne'))
    rw [h1,h2,mul_div_mul_right _ _ hn,div_mul_div_comm]
  simp only [change,pickedEntry,htu,hxu,hty,hxy,hr,child]
  ring

/-- The critical digit either survives, or the opposite child is determined
by its parent. Above/below it a single coordinate is shared. -/
theorem cross_factor (hp : 0 < p) (a : ℕ) (f : ℕ → ℕ → ℕ) (ks : List ℕ)
    (x t y u k : ℕ) (hx : x % p^k = t % p^k)
    (hy : y % p^opp a k = u % p^opp a k)
    (hs : k ∈ ks ∨ y % p^(opp a k+1) = u % p^(opp a k+1)) :
    factor hp a f ks x y * factor hp a f ks t u =
      factor hp a f ks x u * factor hp a f ks t y := by
  unfold factor
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  rcases lt_trichotomy l.val k with h | h | h
  · have hh : x % p^(l.val+1) = t % p^(l.val+1) := Nat.ModEq.of_dvd (Nat.pow_dvd_pow _ h) hx
    rw [same_row hp f ks x t y l hh,same_row hp f ks x t u l hh,mul_comm]
  · subst k
    rcases hs with hs | hs
    · exact cross_keep hp f ks x t y u l hs hx hy
    · rw [same_col hp f ks x y u l hs,same_col hp f ks t y u l hs]
  · have hle : opp a l.val+1 ≤ opp a k := by unfold opp; omega
    have hh : y % p^(opp a l.val+1) = u % p^(opp a l.val+1) :=
      Nat.ModEq.of_dvd (Nat.pow_dvd_pow _ hle) hy
    rw [same_col hp f ks x y u l hh,same_col hp f ks t y u l hh]

#print axioms cross_factor
end Fuglede.Binary

