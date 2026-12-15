import FugledeBlocksFactor

/-! The dephased rank determines the common multiplicity. -/

namespace Fuglede.Blocks
open Finset Matrix

variable {I R : Type*} [Fintype I] [Ring R] [StarRing R] [Algebra ℂ R]
  {P S : I → R} {W : R} (a : Form P S W)

theorem erase_mask (hP : Resolution P) (hS : Resolution S) (W : R) :
    mask P S W (fun _ _ => 1) = W := by
  simp only [mask, Fuglede.Blocks.diag, one_smul, hP.total, one_mul, ← mul_sum,
    hS.total, mul_one]

noncomputable def Form.mean : R := ∑ i, (scale I)⁻¹ • a.L i

section
variable [StarModule ℂ R]

theorem Form.mean_iso (hn : 2 < Fintype.card I) : star a.mean * a.mean = a.Q := by
  have hs (i : I) : star (a.L i) * a.mean = (scale I)⁻¹ • a.Q := by
    rw [mean, mul_sum, Fintype.sum_eq_single i]
    · rw [mul_smul_comm, a.lIso]
    · intro j hj
      rw [mul_smul_comm, a.lOrth _ _ hj.symm, smul_zero]
  conv_lhs => lhs; rw [mean]
  rw [star_sum, sum_mul]
  simp only [star_smul, star_inv₀, scale_star, smul_mul_assoc, hs, smul_smul, ← mul_inv,
    scale_sq, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀
    (Nat.cast_ne_zero.mpr (by omega) : (Fintype.card I : ℂ) ≠ 0)]

end

noncomputable def Form.support : R := a.mean * star a.mean + ∑ i, ∑ j, a.E i j

theorem Form.mean_fixed [StarModule ℂ R] (hn : 2 < Fintype.card I) : a.support * a.mean = a.mean := by
  have hs : a.mean * a.Q = a.mean := by
    simp only [mean, sum_mul, smul_mul_assoc, a.lSource]
  have he (i j : I) : a.E i j * a.mean = 0 := by
    simp only [mean, mul_sum, mul_smul_comm, a.eCross, smul_zero, sum_const_zero]
  rw [support, add_mul, mul_assoc, a.mean_iso hn, hs]
  simp only [sum_mul, he, sum_const_zero, add_zero]

theorem Form.e_fixed [StarModule ℂ R] (i j : I) : a.support * a.E i j = a.E i j := by
  have h : star a.mean * a.E i j = 0 := by
    simp only [mean, star_sum, star_smul, sum_mul, smul_mul_assoc, a.lCross,
      smul_zero, sum_const_zero]
  rw [support, add_mul, mul_assoc, h, mul_zero, zero_add, sum_mul, Fintype.sum_eq_single i]
  · rw [sum_mul, Fintype.sum_eq_single j, a.eIdem]
    intro k hk
    rw [a.eOrth _ _ _ _ (Or.inr hk)]
  · intro k hk
    rw [sum_mul]
    exact sum_eq_zero (fun j' _ => a.eOrth _ _ _ _ (Or.inl hk))

theorem Form.support_equations [StarModule ℂ R] (hP : Resolution P) (hS : Resolution S)
    (hn : 2 < Fintype.card I) :
    a.support * W = W ∧ ∃ V : R, W * V = a.support := by
  have hw (j : I) : W * a.T j = a.mean := by
    have h := a.coupled (fun _ _ => 1) j
    rw [erase_mask hP hS] at h
    simpa only [mean, one_div] using h
  have hv (i j : I) : W * a.V i j = a.E i j := by
    have h := a.scalar (fun _ _ => 1) i j
    rwa [erase_mask hP hS, one_smul] at h
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  constructor
  · have h : W = ∑ j, (a.mean * star (a.T j) + ∑ i, a.E i j * star (a.V i j)) := by
      calc
        W = W * (∑ j, S j) := by rw [hS.total, mul_one]
        _ = _ := by
          rw [mul_sum]
          apply Fintype.sum_congr
          intro j
          rw [← a.inFull, mul_add, mul_sum, ← mul_assoc, hw]
          simp only [← mul_assoc W, hv]
    conv_lhs => rhs; rw [h]
    conv_rhs => rw [h]
    rw [mul_sum]
    apply Fintype.sum_congr
    intro j
    rw [mul_add, mul_sum, ← mul_assoc, a.mean_fixed hn]
    simp only [← mul_assoc a.support, a.e_fixed]
  · refine ⟨a.T t * star a.mean + ∑ i, ∑ j, a.V i j, ?_⟩
    rw [mul_add, ← mul_assoc, hw, support]
    simp only [mul_sum, hv]

section
variable {X : Type*} [Fintype X] [DecidableEq X]
  {P S : I → Matrix X X ℂ} {W : Matrix X X ℂ} (a : Form P S W)

/-- The rank defect of W is exactly (b−1)d. -/
theorem Form.rank_loss (hP : Resolution P) (hS : Resolution S) (hn : 2 < Fintype.card I) :
    dim W + (Fintype.card I - 1) * dim a.Q = Fintype.card X := by
  obtain ⟨hs,V,hv⟩ := a.support_equations hP hS hn
  have hi : a.support * a.support = a.support := by
    conv_lhs => rhs; rw [← hv]
    rw [← mul_assoc, hs, hv]
  have hr : LinearMap.range W.toLin' = LinearMap.range a.support.toLin' := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨W.toLin' x, by rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hs]⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨V.toLin' x, by rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hv]⟩
  have he : (dim W : ℂ) = (dim a.Q : ℂ) + ∑ i, ∑ j, (dim (a.E i j) : ℂ) := by
    rw [show dim W = dim a.support from by unfold dim; rw [hr], ← dim_trace _ hi,
      Form.support, trace_add, trace_mul_comm, a.mean_iso hn, dim_trace _ a.qIdem]
    simp only [trace_sum, dim_trace _ (a.eIdem _ _)]
  have ht : dim W = dim a.Q + ∑ i, ∑ j, dim (a.E i j) := by exact_mod_cast he
  rw [a.size hP, ht, Nat.sub_mul, one_mul]
  have hle := Nat.le_mul_of_pos_left (dim a.Q) (by omega : 0 < Fintype.card I)
  omega

theorem Form.unique (b : Form P S W) (hP : Resolution P) (hS : Resolution S)
    (hn : 2 < Fintype.card I) :
    dim a.Q = dim b.Q ∧ ∀ i j, dim (a.E i j) = dim (b.E i j) := by
  have h := Nat.add_left_cancel ((a.rank_loss hP hS hn).trans (b.rank_loss hP hS hn).symm)
  have he := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card I - 1) h
  refine ⟨he, ?_⟩
  intro i j
  have ht := (a.multiplicities hP i j).symm.trans (b.multiplicities hP i j)
  rw [he] at ht
  exact_mod_cast add_right_cancel ht

end

#print axioms Form.rank_loss
#print axioms Form.unique
end Fuglede.Blocks


