import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Fuglede.Sparse

variable {W X Y Z : Type*}

def Box (f : W → X → Y → Z → ℝ) : Prop :=
  ∀ w x u y v z r, f w x y z - f w x y r - f w x v z + f w x v r =
      f w u y z - f w u y r - f w u v z + f w u v r

def AxisX (f : W → X → Y → Z → ℝ) : Prop :=
  ∃ w x u y z, x ≠ u ∧ 0 < f w x y z ∧ 0 < f w u y z

def AxisY (f : W → X → Y → Z → ℝ) : Prop :=
  ∃ w x y v z, y ≠ v ∧ 0 < f w x y z ∧ 0 < f w x v z

def AxisZ (f : W → X → Y → Z → ℝ) : Prop :=
  ∃ w x y z r, z ≠ r ∧ 0 < f w x y z ∧ 0 < f w x y r

def Periodic (f : W → X → Y → Z → ℝ) : Prop :=
  (∀ w x u y z, f w x y z = f w u y z) ∨
  (∀ w x y v z, f w x y z = f w x v z) ∨
  (∀ w x y z r, f w x y z = f w x y r)

private lemma two_others [Fintype Z] (h : 2 < Fintype.card Z) (z : Z) :
    ∃ r s : Z, z ≠ r ∧ z ≠ s ∧ r ≠ s := by
  classical
  have hh : 1 < (Finset.univ.erase z).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    omega
  obtain ⟨r, s, hr, hs, hrs⟩ := Finset.one_lt_card_iff.mp hh
  exact ⟨r,s,Ne.symm (Finset.mem_erase.mp hr).1, Ne.symm (Finset.mem_erase.mp hs).1,hrs⟩

/-- Local comparison of slices. Two missing axes force equality along
the third direction, for nonnegative arrays of arbitrary weights. -/
theorem period_x [Nontrivial Y] [Fintype Z] (hz : 2 < Fintype.card Z)
    (f : W → X → Y → Z → ℝ) (hn : ∀ w x y z, 0 ≤ f w x y z)
    (hb : Box f) (hy : ¬AxisY f) (hr : ¬ AxisZ f) :
    ∀ w x u y z, f w x y z = f w u y z := by
  have le : ∀ w x u y z, f w x y z ≤ f w u y z := by
    intro w x u y z
    by_contra! h
    have hx : 0 < f w x y z := lt_of_le_of_lt (hn _ _ _ _) h
    obtain ⟨v,hv⟩ := exists_ne y
    obtain ⟨r,s,hzr,hzs,hrs⟩ := two_others hz z
    have left : f w x v z ≤ 0 := le_of_not_gt (fun ha => hy ⟨w,x,y,v,z,hv.symm,hx,ha⟩)
    have across : ∀ t, z ≠ t → 0 < f w u v t := by
      intro t ht
      have right : f w x y t ≤ 0 :=
        le_of_not_gt (fun ha => hr ⟨w,x,y,z,t,ht,hx,ha⟩)
      linarith [hb w x u y v z t,hn w u y t,hn w u v z,hn w x v t]
    exact hr ⟨w,u,v,r,s,hrs,across r hzr,across s hzs⟩
  exact fun w x u y z => le_antisymm (le w x u y z) (le w u x y z)

variable [Nontrivial X] [Nontrivial Y] [Fintype Y] [Fintype Z]

omit [Nontrivial Y] [Fintype Y] in
theorem period_y (hz : 2 < Fintype.card Z)
    (f : W → X → Y → Z → ℝ) (hn : ∀ w x y z, 0 ≤ f w x y z)
    (hb : Box f) (hx : ¬AxisX f) (hr : ¬ AxisZ f) :
    ∀ w x y v z, f w x y z = f w x v z := by
  let g (w : W) (y : Y) (x : X) (z : Z) := f w x y z
  have hgb : Box g := by
    intro w y v x u z r
    dsimp [g]
    linarith [hb w x u y v z r]
  have hgy : ¬ AxisY g := by
    rintro ⟨w,y,x,u,z,h1,h2,h3⟩
    exact hx ⟨w,x,u,y,z,h1,h2,h3⟩
  have hgz : ¬ AxisZ g := by
    rintro ⟨w,y,x,z,r,h1,h2,h3⟩
    exact hr ⟨w,x,y,z,r,h1,h2,h3⟩
  exact fun w x y v z => period_x hz g (fun a b c d => hn a c b d) hgb hgy hgz w y v x z

omit [Nontrivial Y] [Fintype Z] in
theorem period_z (hy : 2 < Fintype.card Y)
    (f : W → X → Y → Z → ℝ) (hn : ∀ w x y z, 0 ≤ f w x y z)
    (hb : Box f) (hx : ¬AxisX f) (hr : ¬ AxisY f) :
    ∀ w x y z r, f w x y z = f w x y r := by
  let g (w : W) (z : Z) (x : X) (y : Y) := f w x y z
  have hgb : Box g := by
    intro w z r x u y v
    dsimp [g]
    linarith [hb w x u y v z r]
  have hgy : ¬ AxisY g := by
    rintro ⟨w,z,x,u,y,h1,h2,h3⟩
    exact hx ⟨w,x,u,y,z,h1,h2,h3⟩
  have hgz : ¬ AxisZ g := by
    rintro ⟨w,z,x,y,v,h1,h2,h3⟩
    exact hr ⟨w,x,y,v,z,h1,h2,h3⟩
  exact fun w x y z r => period_x hy g (fun a b c d => hn a c d b) hgb hgy hgz w z r x y

/-- The disjoint-axis, joint top-zero case. The box condition is the
mixed difference consequence of vanishing at all full-support characters. -/
theorem three_axis_period (hy : 2 < Fintype.card Y) (hz : 2 < Fintype.card Z)
    (A B : W → X → Y → Z → ℝ)
    (ha : ∀ w x y z, 0 ≤ A w x y z) (hb : ∀ w x y z, 0 ≤ B w x y z)
    (hA : Box A) (hB : Box B)
    (h1 : AxisX A → ¬ AxisX B) (h2 : AxisY A → ¬ AxisY B)
    (h3 : AxisZ A → ¬ AxisZ B) :
    Periodic A ∨ Periodic B := by
  by_cases ax : AxisX A
  · by_cases ay : AxisY A
    · exact Or.inr (Or.inr (Or.inr (period_z hy B hb hB (h1 ax) (h2 ay))))
    by_cases az : AxisZ A
    · exact Or.inr (Or.inr (Or.inl (period_y hz B hb hB (h1 ax) (h3 az))))
    exact Or.inl (Or.inl (period_x hz A ha hA ay az))
  by_cases ay : AxisY A
  · by_cases az : AxisZ A
    · exact Or.inr (Or.inl (period_x hz B hb hB (h2 ay) (h3 az)))
    exact Or.inl (Or.inr (Or.inl (period_y hz A ha hA ax az)))
  exact Or.inl (Or.inr (Or.inr (period_z hy A ha hA ax ay)))

#print axioms period_x
#print axioms three_axis_period
end Fuglede.Sparse

