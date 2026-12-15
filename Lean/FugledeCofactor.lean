import FugledeCyclic

/-! An obstruction from the sizes of proper divisors of the cofactor.
It only requires one row and one column count per active parent. -/
open Finset
namespace Fuglede.Cofactor

variable {p c a b : ℕ}

/-- All proper divisors of c are smaller than p. -/
def Short (p c : ℕ) : Prop := ∀ d, d ∣ c → d < c → d < p

theorem short_of_prime (hp : p.Prime) (hc : c.Prime) : Short p c := by
  intro d hd h
  rcases (Nat.dvd_prime hc).mp hd with h' | h'
  · exact h' ▸ hp.one_lt
  · omega

theorem short_of_lt_twice (h : c < 2*p) : Short p c := by
  intro d hd hdc
  obtain ⟨t,ht⟩ := hd
  have h2 : 2 ≤ t := by
    by_contra hn
    have hh : t = 0 ∨ t = 1 := by omega
    rcases hh with rfl | rfl <;> simp at ht <;> omega
  have := Nat.mul_le_mul_left d h2
  omega

theorem small_coprime (hc : 0 < c) (hs : Short p c) (ha : 0 < a) (h : p*a ≤ c) :
    c.Coprime a := by
  let g := c.gcd a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hc
  have hga : g ∣ a := Nat.gcd_dvd_right _ _
  have hgc : g ∣ c := Nat.gcd_dvd_left _ _
  obtain ⟨d,hd⟩ := hgc
  have h1 := Nat.mul_le_mul_left p (Nat.le_of_dvd ha hga)
  have hpd : p ≤ d := Nat.le_of_mul_le_mul_left (by rw [mul_comm g p,← hd]; exact h1.trans h) hg
  have hdc : d ∣ c := ⟨g,by rw [mul_comm,← hd]⟩
  have he : d = c := le_antisymm (Nat.le_of_dvd hc hdc)
    (le_of_not_gt (fun hlt => (hs d hdc hlt).not_ge hpd))
  change g = 1
  apply Nat.eq_of_mul_eq_mul_right hc
  rw [one_mul]
  rw [he] at hd
  exact hd.symm

/-- At a first active crossing followed by another one, the smaller
column child is strictly below c. The smaller row child is a p-unit. -/
theorem unit_side (hp : p.Prime) (hpc : ¬ p ∣ c) (hs : Short p c)
    (ha : 0 < a) (hac : a ≤ c) (hb : 0 < b) (hbc : b < c)
    (hloc : c ∣ a*b) : ¬ p ∣ a := by
  rintro ⟨t,rfl⟩
  have ht : 0 < t := Nat.pos_of_ne_zero (by intro he; simp [he] at ha)
  have hcp : c.Coprime p := (hp.coprime_iff_not_dvd.mpr hpc).symm
  have hct := small_coprime (hb.trans hbc) hs ht hac
  have hd : c ∣ b := (hcp.mul_right hct).dvd_of_dvd_mul_left hloc
  exact hbc.not_ge (Nat.le_of_dvd hb hd)

/-- Abstract obstruction for two nested branching rectangles. -/
theorem no_pair (hp : p.Prime) (hpc : ¬ p ∣ c) (hs : Short p c)
    {x y : ℕ}
    (ha : 0 < a) (hac : a ≤ c) (hb : 0 < b) (hbc : b < c)
    (hx : 0 < x) (hxc : x < c) (hy : 0 < y) (hyc : y ≤ c)
    (hfirst : c ∣ a*b) (hlast : c ∣ x*y) (hcross : p ∣ a*y) : False := by
  rcases hp.dvd_mul.mp hcross with hu | hu
  · exact unit_side hp hpc hs ha hac hb hbc hfirst hu
  · exact unit_side hp hpc hs hy hyc hx hxc (mul_comm x y ▸ hlast) hu

#print axioms no_pair

open Cyclic

variable {I J : Type*} [Fintype I] [Fintype J] {A : I → ℕ} {B : J → ℕ}
variable {i j k l u v x y : ℕ}

/-- One row or column child, with position k counted from zero. -/
def cell (A : I → ℕ) (p k u : ℕ) (t : Fin p) : Finset I :=
  fibre A (p^(k+1)) (u+p^k*t.val)

theorem cell_parent {t : Fin p} {z : I} (hz : z ∈ cell A p k u t) :
    z ∈ fibre A (p^k) u := by
  have h : A z ≡ u+p^k*t.val [MOD p^(k+1)] := (mem_filter.mp hz).2
  have he := h.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ k))
  have hu : u+p^k*t.val ≡ u [MOD p^k] := by
    simp [Nat.ModEq]
  exact mem_filter.mpr ⟨mem_univ _,he.trans hu⟩

theorem unique_child (hp : p.Prime) {s t : Fin p} {z w : I}
    (hz : z ∈ cell A p k u s) (hw : w ∈ cell A p k u t)
    (he : A z % p^(k+1) = A w % p^(k+1)) : s = t := by
  have h1 : A z ≡ u+p^k*s.val [MOD p^(k+1)] := (mem_filter.mp hz).2
  have h2 : A w ≡ u+p^k*t.val [MOD p^(k+1)] := (mem_filter.mp hw).2
  have h : u+p^k*s.val ≡ u+p^k*t.val [MOD p^(k+1)] := h1.symm.trans (Nat.ModEq.trans he h2)
  rw [pow_succ] at h
  have ht := Nat.ModEq.mul_left_cancel' (pow_ne_zero k hp.ne_zero) (h.add_left_cancel' u)
  unfold Nat.ModEq at ht
  rw [Nat.mod_eq_of_lt s.isLt,Nat.mod_eq_of_lt t.isLt] at ht
  exact Fin.ext ht

theorem minimum_child (hp : p.Prime) (A : I → ℕ) (k u : ℕ) :
    ∃ t : Fin p, p * (cell A p k u t).card ≤ (fibre A (p^k) u).card := by
  classical
  let F := cell A p k u
  have hsub : univ.biUnion F ⊆ fibre A (p^k) u := by
    intro z hz
    obtain ⟨_,_,ht⟩ := mem_biUnion.mp hz
    exact cell_parent ht
  have hd : (↑(univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint F := by
    intro s _ t _ hst
    exact disjoint_left.mpr (fun _ hs ht => hst (unique_child hp hs ht rfl))
  have : Nonempty (Fin p) := ⟨⟨0,hp.pos⟩⟩
  obtain ⟨t,_,ht⟩ := exists_min_image univ (fun t => (F t).card) univ_nonempty
  refine ⟨t,?_⟩
  calc
    _ = ∑ _ : Fin p, (F t).card := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    _ ≤ ∑ s, (F s).card := sum_le_sum ht
    _ = _ := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hsub

theorem parent_strict (hp : p.Prime) (hik : i < k)
    (hf : ∀ t, 0 < (cell A p i u t).card) (x : ℕ) :
    (fibre A (p^k) x).card < Fintype.card I := by
  classical
  rw [← card_univ]
  apply card_lt_card
  refine ⟨subset_univ _,?_⟩
  intro hall
  let s : Fin p := ⟨0,hp.pos⟩
  let t : Fin p := ⟨1,hp.one_lt⟩
  obtain ⟨z,hz⟩ := card_pos.mp (hf s)
  obtain ⟨w,hw⟩ := card_pos.mp (hf t)
  have h1 : A z ≡ x [MOD p^k] := (mem_filter.mp (hall (mem_univ z))).2
  have h2 : A w ≡ x [MOD p^k] := (mem_filter.mp (hall (mem_univ w))).2
  have he := (h1.trans h2.symm).of_dvd (Nat.pow_dvd_pow p hik)
  exact Nat.zero_ne_one (congrArg Fin.val (unique_child hp hz hw he))

/-- An active parent specified only through the flat trace identity. -/
def Active (A : I → ℕ) (B : J → ℕ) (p i j u v : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ s t, ∃ r : ℕ,
    p * ((cell A p i u s).card * (cell B p j v t).card) =
    Fintype.card I * (p*r+d)

theorem data_of_active (hp : p.Prime) (hc : 0 < c) (hm : Fintype.card I = p*c)
    (hg : Active A B p i j u v) :
    (∀ s, 0 < (cell A p i u s).card) ∧ (∀ t, 0 < (cell B p j v t).card) ∧
    ∀ s t, c ∣ (cell A p i u s).card * (cell B p j v t).card := by
  obtain ⟨d,hd,h⟩ := hg
  have hall (s t) : 0 < (cell A p i u s).card * (cell B p j v t).card ∧
      c ∣ (cell A p i u s).card * (cell B p j v t).card := by
    obtain ⟨r,hr⟩ := h s t
    rw [hm,mul_assoc p c] at hr
    rw [Nat.eq_of_mul_eq_mul_left hp.pos hr]
    exact ⟨Nat.mul_pos hc (by omega),dvd_mul_right ..⟩
  let z : Fin p := ⟨0,hp.pos⟩
  exact ⟨fun s => Nat.pos_of_mul_pos_right (hall s z).1,
    fun t => Nat.pos_of_mul_pos_left (hall z t).1, fun s t => (hall s t).2⟩

#print axioms minimum_child
#print axioms data_of_active

variable [DecidableEq I] [DecidableEq J]
variable {N a0 : ℕ} {ζ : ℂ}

/-- The earlier row and later column meet at an integral cut.
A strict inequality in each of the opposite trees supplies the second
input of unit_side. No determinant norm estimate is used. -/
theorem ordered_impossible (hp : p.Prime) (hc : 0 < c) (hpc : ¬p ∣ c) (hs : Short p c)
    (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (hd : p^a0 ∣ N)
    (hA : ∀ z, A z < N) (hr : rows ζ A B) (e : I ≃ J) (hm : Fintype.card I = p*c)
    (hg : Active A B p i j u v) (hf : Active A B p k l x y)
    (hij : i+j+1 = a0) (hkl : k+l+1 = a0) (hik : i < k) : False := by
  have hjl : l < j := by omega
  obtain ⟨h1,h2,hd1⟩ := data_of_active hp hc hm hg
  obtain ⟨h3,h4,hd2⟩ := data_of_active hp hc hm hf
  obtain ⟨s,hs1⟩ := minimum_child hp A i u
  obtain ⟨t,ht1⟩ := minimum_child hp B j v
  obtain ⟨w,hw1⟩ := minimum_child hp A k x
  obtain ⟨z,hz1⟩ := minimum_child hp B l y
  have hm' : Fintype.card J = p*c := (Fintype.card_congr e).symm.trans hm
  have ha := (card_le_univ (fibre A (p^i) u)).trans_eq hm
  have hb := (card_le_univ (fibre B (p^l) y)).trans_eq hm'
  have hx := (parent_strict hp hik h1 x).trans_eq hm
  have hy := (parent_strict hp hjl h4 v).trans_eq hm'
  apply no_pair hp hpc hs (h1 s) (Nat.le_of_mul_le_mul_left (hs1.trans ha) hp.pos)
    (h2 t) (Nat.lt_of_mul_lt_mul_left (ht1.trans_lt hy))
    (h3 w) (Nat.lt_of_mul_lt_mul_left (hw1.trans_lt hx))
    (h4 z) (Nat.le_of_mul_le_mul_left (hz1.trans hb) hp.pos) (hd1 s t) (hd2 w z)
  have hsum : p^(i+1) * p^(l+1) ∣ N := by
    rw [← pow_add]
    exact dvd_trans (Nat.pow_dvd_pow p (by omega : i+1+(l+1) ≤ a0)) hd
  obtain ⟨q,hq⟩ := hsum
  have hN : N = (p^(i+1)*q)*p^(l+1) := by rw [hq,mul_right_comm]
  have hne : Fintype.card I ≠ 0 := hm ▸ (Nat.mul_pos hp.pos hc).ne'
  exact dvd_trans (show p ∣ Fintype.card I by rw [hm]; exact dvd_mul_right ..)
    (spectral_crossed hn hz hA hr e hne hp hN (dvd_mul_right (p^(i+1)) q) _ _)

/-- For cofactor c with all proper divisors below p, even if c is huge,
two positive Fourier multiplicities can only occur at the same depth. -/
theorem unique_layer (hp : p.Prime) (hc : 0 < c) (hpc : ¬p ∣ c) (hs : Short p c)
    (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (hd : p^a0 ∣ N)
    (hA : ∀ z, A z < N) (hr : rows ζ A B) (e : I ≃ J) (hm : Fintype.card I = p*c)
    (hg : Active A B p i j u v) (hf : Active A B p k l x y)
    (hij : i+j+1 = a0) (hkl : k+l+1 = a0) : i = k := by
  apply le_antisymm
  · exact le_of_not_gt (ordered_impossible hp hc hpc hs hn hz hd hA hr e hm hf hg hkl hij)
  · exact le_of_not_gt (ordered_impossible hp hc hpc hs hn hz hd hA hr e hm hg hf hij hkl)

#print axioms unique_layer
end Fuglede.Cofactor
