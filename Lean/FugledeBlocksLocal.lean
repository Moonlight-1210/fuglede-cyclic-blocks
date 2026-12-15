import FugledeBlocksCuts

/-! Local determinant and dimensions without any matrix hypotheses
beyond row orthogonality of the cyclic Fourier minor. -/

namespace Fuglede.Blocks
open Matrix Finset Fuglede.Cyclic Fuglede.Digits
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
  {p a h l N w : ℕ} {ζ : ℂ} {A B y : X → ℕ}

theorem selected_row (hp : 0 < p) (g : Parent p a) (ks : List ℕ) (hk : g.1.val ∈ ks) :
    ∃ α : Fin p → ℂ, ∀ i j, selected p a (fun _ _ => 0) ks g i j =
      fourierMask (root p 1) i j * α i := by
  induction ks with
  | nil => simp at hk
  | cons k ks ih =>
    rw [selected]
    split
    next he =>
      let m := rpack p (fun l => digit p (opp a l) g.2.2.val) ks
      refine ⟨fun i => root p (ks.length+1) ^ (i.val*m), ?_⟩
      intro i j
      rw [localMask, Matrix.of_apply, add_zero, Nat.mod_eq_of_lt i.isLt, mul_add, pow_add,
        mul_left_comm _ (p^ks.length), pow_mul _ (p^ks.length), Nat.add_comm ks.length 1,
        root_lower hp]
      rfl
    next he => exact ih ((List.mem_cons.mp hk).resolve_left he)

theorem grid_hadamard (hp : 0 < p) (g : Parent p a) : Hadamard (gridH g) where
  phase := selected_flat hp _ _ g
  rows := by
    intro i t hit
    have hu := selected_keep hp (fun _ _ => 0) (List.range a) g (List.mem_range.mpr g.1.isLt)
    have he := congrArg (fun M => M i t) hu
    simpa only [gridH, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, if_neg hit, smul_zero] using he

theorem grid_root (hp : 0 < p) (hr : ζ^w = root p a) (hl : h+(l+1) = a) :
    edgeRoot p h l w ζ = root p 1 := by
  rw [edgeRoot, mul_comm (p^h), pow_mul, hr, ← pow_mul, ← pow_add]
  have he : a = 1 + (h+l) := by omega
  rw [he, root_lower hp]

theorem grid_common (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (he : N = p^a*w) (hw : ¬ p ∣ w) (hr0 : ζ^w = root p a)
    (hA : ∀ i, A i < N) (hr : rows ζ A B)
    (hy : ∀ z, B z ≡ w*y z [MOD p^a]) (g : Parent p a) :
    Common (rowKids p g.1.val g.2.1.val A)
      (fun j => push ζ A B (rowKids p (opp a g.1.val) g.2.2.val y j)) (gridH g) := by
  have hl : g.1.val + (opp a g.1.val + 1) = a := by unfold opp; omega
  have hc := scaled_common hp hn hz he hw hA hr hy hl g.2.1.val g.2.2.val
  rw [grid_root hp.pos hr0 hl] at hc
  obtain ⟨α,hα⟩ := selected_row hp.pos g (List.range a) (List.mem_range.mpr g.1.isLt)
  intro i t hit j k
  have hg (b : Fin p) : star (gridH g i b) * gridH g t b =
      (star (α i) * α t) * (star (fourierMask (root p 1) i b) * fourierMask (root p 1) t b) := by
    rw [gridH, hα, hα, star_mul]
    ring
  rw [hg j, hg k, mul_smul, mul_smul, hc i t hit j k]
  simp only [smul_smul, mul_assoc]

def rowCount (A : X → ℕ) (g : Parent p a) (i : Fin p) : ℕ :=
  (fibre A (p^(g.1.val+1)) (g.2.1.val + p^g.1.val * i.val)).card

def columnCount (w : ℕ) (B : X → ℕ) (g : Parent p a) (j : Fin p) : ℕ :=
  (fibre B (p^(opp a g.1.val+1)) (w * (g.2.2.val + p^opp a g.1.val * j.val))).card

/-- The cyclic parent theorem in ambient coordinates. Equal multiplicity
d for every one of the p² child pairs and all scalar matrices Z. -/
theorem cyclic_parent (hp : p.Prime) (hbig : 2 < p) (hn : 0 < N)
    (hz : IsPrimitiveRoot ζ N) (he : N = p^a*w) (hw : ¬ p ∣ w) (hr0 : ζ^w = root p a)
    (hA : ∀ i, A i < N) (hr : rows ζ A B) (hm : Fintype.card X ≠ 0)
    (hy : ∀ z, B z ≡ w*y z [MOD p^a]) (g : Parent p a) :
    let D := gridD (fourier ζ A B) (back ζ A B) A y g
    let M := gridM (fourier ζ A B) (back ζ A B) A y g
    D * D = D ∧ (∀ Z, D * M Z = M Z ∧ M Z * D = M Z) ∧
    ∃ d : ℕ, ∃ r : Fin p → Fin p → ℕ, ∃ c : ℂ, c ≠ 0 ∧
      dim D = p * d + ∑ i, ∑ j, r i j ∧
      (∀ i j, ((if valid g then rowCount A g i else 0 : ℕ) : ℂ) *
          columnCount w B g j / Fintype.card X = (r i j : ℂ) + (d : ℂ) / p) ∧
      ∀ Z, (1 - D + M Z).det = c * Z.det ^ d * ∏ i, ∏ j, Z i j ^ r i j := by
  intro D M
  by_cases hv : valid g
  · have hl : g.1.val + (opp a g.1.val + 1) = a := by unfold opp; omega
    have p0 := kids hp g.1.val g.2.1.val A
    have s0 := push_children hn hz hr hm (kids hp (opp a g.1.val) g.2.2.val y)
    have h1 := fun i : Fin p => scaled_commuting hp hn hz he hw hA hr hy (g.1.val+1)
      (opp a g.1.val) (by omega) (g.2.1.val + p^g.1.val * i.val) g.2.2.val
    have h2 := fun j : Fin p => (scaled_commuting hp hn hz he hw hA hr hy g.1.val
      (opp a g.1.val + 1) hl.le g.2.1.val (g.2.2.val + p^opp a g.1.val * j.val)).symm
    have hc := grid_common hp hn hz he hw hr0 hA hr hy g
    obtain ⟨d,r,c,hc0,hd,ht,hdet⟩ := ambient_determinant p0 s0 h1 h2
      (grid_hadamard hp.pos g) hc (by simpa using hbig)
    rw [Fintype.card_fin] at hd
    have hD : D = axis A (p^g.1.val) g.2.1.val *
        push ζ A B (axis y (p^opp a g.1.val) g.2.2.val) := by
      unfold D gridD
      rw [if_pos hv]
      rfl
    have hM (Z) : M Z = transition (rowKids p g.1.val g.2.1.val A)
        (fun j => push ζ A B (rowKids p (opp a g.1.val) g.2.2.val y j)) (gridH g) Z := by
      unfold M gridM
      rw [if_pos hv]
      rfl
    simp only [hD, hM, if_pos hv]
    refine ⟨(p0.meet s0 h1).parent.1, (fun Z => ambient_support p0 s0 h1 h2 (gridH g) Z),
      d,r,c,hc0,hd,?_,hdet⟩
    intro i j
    have ht' := ht i j
    rw [Fintype.card_fin] at ht'
    rw [← ht']
    unfold rowKids
    rw [← scaled_axis hp hw hy (show opp a g.1.val+1 ≤ a by omega)]
    exact (trace_count hn hz A B _ _ _ _).symm
  · have hD : D = 0 := if_neg hv
    have hM (Z) : M Z = 0 := if_neg hv
    have hd : dim (0 : Matrix X X ℂ) = 0 := by
      have h := dim_trace (0 : Matrix X X ℂ) (by simp)
      rw [trace_zero] at h
      exact_mod_cast h.symm
    rw [hD]
    refine ⟨by simp, by simp [hM], 0, (fun _ _ => 0), 1, one_ne_zero, ?_, ?_, ?_⟩
    · simp [hd]
    · simp [hv]
    · simp [hM]

#print axioms cyclic_parent

end
end Fuglede.Blocks



