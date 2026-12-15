import FugledeDigitsChain
import FugledeBlocksGrid

/-! The path identity on the canonical digit grid. -/

noncomputable section
open Matrix Finset Fuglede.Blocks
namespace Fuglede.Digits

variable {X : Type*} [Fintype X] [DecidableEq X] {p a : ℕ}

private theorem axis_restrict (x : X → ℕ) (d e u : ℕ) (i : X) (h : e ∣ d) :
    axis x d (x i) * axis x e u =
      if x i % e = u % e then axis x d (x i) else 0 := by
  rw [axis,axis,diagonal_mul_diagonal]
  split
  next he =>
    congr 1
    funext r
    split
    next hr =>
      have h' : x r % e = x i % e := Nat.ModEq.of_dvd h hr
      simp [h',he]
    · simp
  next he =>
    rw [← Matrix.diagonal_zero]
    congr 1
    funext r
    split
    next hr =>
      have h' : x r % e = x i % e := Nat.ModEq.of_dvd h hr
      simp [h',he]
    · simp

private theorem axis_comm (x : X → ℕ) (d e u v : ℕ) :
    axis x d u * axis x e v = axis x e v * axis x d u := by
  rw [axis,axis,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext r
  exact mul_comm _ _

private theorem column_restrict (U V : Matrix X X ℂ) (y : X → ℕ)
    (hVU : V * U = 1) (e v : ℕ) (j : X) :
    U * axis y e v * V * oneColumn U j =
      if y j % e = v % e then oneColumn U j else 0 := by
  rw [oneColumn, ← Matrix.mul_assoc, Matrix.mul_assoc (U * axis y e v), hVU, Matrix.mul_one,
    Matrix.mul_assoc, axis, diagonal_mul_diagonal]
  by_cases he : y j % e = v % e
  · rw [if_pos he]
    congr 2
    funext r
    by_cases h : j = r
    · subst r; simp [he]
    · simp [h]
  rw [if_neg he]
  have hz : (fun i => (if y i % e = v % e then (1:ℂ) else 0) *
      (if j = i then (1:ℂ) else 0)) = fun _ => 0 := by
    funext r
    by_cases h : j = r
    · subst r; simp [he]
    · simp [h]
  rw [hz, diagonal_zero, Matrix.mul_zero]

private theorem digit_hit (hp : 0 < p) (x h u : ℕ) (hu : u < p^h) (i : Fin p) :
    (x % p^(h+1) = (u + p^h * i.val) % p^(h+1)) ↔
      x % p^h = u ∧ digit p h x = i.val := by
  constructor
  · intro he
    have ht := child_implies_parent he
    rw [Nat.mod_eq_of_lt hu] at ht
    refine ⟨ht,?_⟩
    have hd := congrArg (fun n : ℕ => n / p^h) he
    rw [pow_succ,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
      Nat.add_mul_div_left _ _ (Nat.pow_pos hp), Nat.div_eq_of_lt hu, zero_add,
      Nat.mod_eq_of_lt i.isLt] at hd
    exact hd
  · rintro ⟨he,hi⟩
    unfold digit at hi
    rw [pow_succ,Nat.mod_mul,he,hi, Nat.mod_mul (x := u + p^h * i.val),
      Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (Nat.pow_pos hp),
      Nat.div_eq_of_lt hu,zero_add,Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt hu]

private theorem cut_step (U V : Matrix X X ℂ) (x y : X → ℕ)
    (hcomm : ∀ h l, h + l ≤ a → ∀ u v, axis x (p^h) u * (U*axis y (p^l) v*V) =
      (U*axis y (p^l) v*V)*axis x (p^h) u)
    (Z : Parent p a → Matrix (Fin p) (Fin p) ℂ) (i : X) (k : ℕ) (hk : k < a) :
    let L := ambientLayer (fun g : Parent p a => g.1.val) (gridD U V x y) (gridM U V x y) Z
    outCut p x i (k+1) * L k * outCut p x i k = outCut p x i (k+1) * L k := by
  let P := outCut p x i k
  let Q := outCut p x i (k+1)
  have hqp : Q * P = Q := by
    unfold P Q outCut
    rw [axis_restrict _ _ _ _ _ (Nat.pow_dvd_pow p (by omega)),if_pos rfl]
  have hpiece (d u l v : ℕ) (hl : k+l ≤ a) :
      Q * (axis x d u * (U * axis y (p^l) v * V)) * P =
      Q * (axis x d u * (U * axis y (p^l) v * V)) := by
    have he : P * (U * axis y (p^l) v * V) = (U * axis y (p^l) v * V) * P :=
      hcomm k l hl _ _
    have hc : axis x d u * P = P * axis x d u := axis_comm _ _ _ _ _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← he, ← Matrix.mul_assoc (axis x d u), hc,
      Matrix.mul_assoc P, ← Matrix.mul_assoc Q P,hqp]
  dsimp only [ambientLayer]
  change Q * (1 + _) * P = Q * (1 + _)
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hqp, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply sum_congr rfl
  intro g hg
  have he := (mem_filter.mp hg).2
  rw [gridM,gridD]
  split
  · simp only [Matrix.mul_sub,Matrix.sub_mul]
    congr 1
    · simp only [transition, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      apply Fintype.sum_congr
      intro r
      apply Fintype.sum_congr
      intro s
      congr 1
      exact hpiece _ _ _ _ (by unfold opp; omega)
    · exact hpiece _ _ _ _ (by unfold opp; omega)
  · simp

private theorem joint (U V : Matrix X X ℂ) (x y : X → ℕ)
    (hVU : V * U = 1) (i j : X) (k d e u v : ℕ) (hd : d ∣ p^(k+1)) :
    outCut p x i (k+1) * (axis x d u * (U * axis y e v * V)) * oneColumn U j =
      if x i % d = u % d ∧ y j % e = v % e then outCut p x i (k+1) * oneColumn U j else 0 := by
  unfold outCut
  rw [← Matrix.mul_assoc,axis_restrict _ _ _ _ _ hd,Matrix.mul_assoc,column_restrict U V y hVU]
  by_cases hx : x i % d = u % d <;> by_cases hy : y j % e = v % e <;> simp [hx,hy]

private theorem parent_joint (hp : 0 < p) (U V : Matrix X X ℂ) (x y : X → ℕ)
    (hVU : V * U = 1) (i j : X) (k : Fin a) (g : Parent p a) (hlevel : g.1.val = k.val)
    (Z : Parent p a → Matrix (Fin p) (Fin p) ℂ) :
    let Q := outCut p x i (k.val+1)
    let F := oneColumn U j
    let m := parent hp a (x i) (y j) k
    Q * (gridM U V x y g (Z g) - gridD U V x y g) * F =
      if g = m then
        (edgeVal hp a (x i) (y j) Z k * star (edgeVal hp a (x i) (y j) gridH k)) • (Q * F)
          - Q * F
      else 0 := by
  intro Q F m
  have hmv : valid m := ⟨Nat.mod_lt _ (Nat.pow_pos hp),Nat.mod_lt _ (Nat.pow_pos hp)⟩
  by_cases hv : valid g
  · rw [gridM,gridD,if_pos hv,if_pos hv, Matrix.mul_sub, Matrix.sub_mul]
    have hu : g.2.1.val < p^k.val := hlevel ▸ hv.1
    have hw : g.2.2.val < p^opp a k.val := hlevel ▸ hv.2
    have hpar : (x i % p^k.val = g.2.1.val ∧ y j % p^opp a k.val = g.2.2.val) ↔ g = m := by
      constructor
      · rintro ⟨hx,hy⟩
        exact Prod.ext (Fin.ext hlevel) (Prod.ext (Fin.ext hx.symm) (Fin.ext hy.symm))
      · intro he
        rw [he]
        exact ⟨rfl,rfl⟩
    let e := child hp a (x i) (y j) k.val
    have hsel (r s : Fin p) :
        Q * (rowKids p g.1.val g.2.1.val x r *
          (U * rowKids p (opp a g.1.val) g.2.2.val y s * V)) * F =
        if g = m ∧ r = e.1 ∧ s = e.2 then Q * F else 0 := by
      unfold Q F rowKids
      rw [hlevel, joint U V x y hVU i j k.val _ _ _ _ (dvd_refl _)]
      simp only [digit_hit hp _ _ _ hu, digit_hit hp _ _ _ hw, ← hpar,
        Fin.ext_iff,e, child]
      split <;> split <;> first | rfl | tauto
    have hd : Q * (axis x (p^g.1.val) g.2.1.val *
        (U * axis y (p^opp a g.1.val) g.2.2.val * V)) * F =
        if g = m then Q * F else 0 := by
      unfold Q F
      rw [hlevel, joint U V x y hVU i j k.val _ _ _ _ (Nat.pow_dvd_pow p (Nat.le_succ _)),
        Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hw]
      simp only [hpar]
    rw [hd]
    simp only [transition,Matrix.mul_sum,Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,hsel]
    by_cases hgm : g = m
    · rw [if_pos hgm,if_pos hgm]
      rw [Fintype.sum_eq_single e.1]
      · rw [Fintype.sum_eq_single e.2]
        · simp only [hgm,true_and,if_true]
          rfl
        · intro s hs
          simp [hs]
      · intro r hr
        simp [hr]
    · simp [hgm]
  · have hne : g ≠ m := fun h => hv (h.symm ▸ hmv)
    rw [gridM,gridD,if_neg hv,if_neg hv, if_neg hne]
    simp

/-- There is one contribution per pair of labels at each level. -/
theorem grid_chain (hp : 0 < p) (U V A0 : Matrix X X ℂ) (x y : X → ℕ)
    (hκ : kernel p a A0 x y = U) (hVU : V * U = 1)
    (hcomm : ∀ h l, h + l ≤ a → ∀ u v, axis x (p^h) u * (U*axis y (p^l) v*V) =
      (U*axis y (p^l) v*V)*axis x (p^h) u)
    (Z : Parent p a → Matrix (Fin p) (Fin p) ℂ) :
    (paths hp a A0 x y).mask Z =
      Path.chain (ambientLayer (fun g : Parent p a => g.1.val) (gridD U V x y)
        (gridM U V x y) Z) a * U := by
  apply chain_to_mask hp x y A0 U _ gridH Z (selected_flat hp _ _)
    ((full_character hp a A0 x y).trans hκ) (cut_step U V x y hcomm Z)
  intro i j k
  let g := parent hp a (x i) (y j) k
  let s := univ.filter (fun t : Parent p a => t.1.val = k.val)
  have hg : g ∈ s := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [ambientLayer, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_sum,
    Matrix.sum_mul, sum_eq_single_of_mem g hg]
  · rw [parent_joint hp U V x y hVU i j k g rfl Z, if_pos rfl]
    abel
  · intro l hl hne
    rw [parent_joint hp U V x y hVU i j k l (mem_filter.mp hl).2 Z, if_neg hne]

#print axioms grid_chain
end Fuglede.Digits

