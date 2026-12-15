import FugledeBlocksDet

/-!
# Exact local factorization of the mask determinant

The normalization is fixed by an explicit reference map. In particular
the constant is common to all masks, even when the scalar mask or its
image is singular.
-/

open Finset
namespace Fuglede.Blocks
namespace Form

variable {I R : Type*} [Fintype I] [Ring R] [StarRing R] [Algebra ℂ R]
variable {P S : I → R} {W : R} (a : Form P S W)

/-- The operator identifying the input frame with the output frame. -/
def anchor : R :=
  ∑ j, (a.L j * star (a.T j) + ∑ i, a.E i j * star (a.V i j))

/-- Independent scalars, acting by the identity on the coupled part. -/
def singles (Z : I → I → ℂ) : R :=
  1 + ∑ u : I × I, (Z u.1 u.2 - 1) • a.E u.1 u.2

/-- Matrix action on the coupled part, acting by the identity on the rest. -/
def lift [DecidableEq I] (A : Matrix I I ℂ) : R :=
  1 + ∑ i, ∑ j, (A-1) i j • (a.L i * star (a.L j))

theorem singles_l (Z : I → I → ℂ) (j : I) : a.singles Z * a.L j = a.L j := by
  simp only [singles, add_mul, one_mul, sum_mul, smul_mul_assoc, a.eCross, smul_zero,
    sum_const_zero, add_zero]

theorem singles_e (Z : I → I → ℂ) (i j : I) :
    a.singles Z * a.E i j = Z i j • a.E i j := by
  rw [singles, add_mul, one_mul, sum_mul, Fintype.sum_eq_single (i,j)]
  · rw [smul_mul_assoc, a.eIdem, sub_smul, one_smul, add_sub_cancel]
  · rintro ⟨k,l⟩ h
    have hkl : k ≠ i ∨ l ≠ j := by
      by_contra! he
      exact h (Prod.ext he.1 he.2)
    rw [smul_mul_assoc, a.eOrth k l i j hkl, smul_zero]

variable [DecidableEq I]

theorem lift_l (A : Matrix I I ℂ) (j : I) :
    a.lift A * a.L j = ∑ i, A i j • a.L i := by
  have h : ∀ i, (∑ k, (A-1) i k • (a.L i * star (a.L k))) * a.L j =
      (A-1) i j • a.L i := by
    intro i
    rw [sum_mul, Fintype.sum_eq_single j]
    · rw [smul_mul_assoc, mul_assoc, a.lIso, a.lSource]
    · intro k hk
      rw [smul_mul_assoc, mul_assoc, a.lOrth _ _ hk, mul_zero, smul_zero]
  rw [lift, add_mul, one_mul, sum_mul]
  simp only [h]
  simp only [Matrix.sub_apply, Matrix.one_apply, sub_smul, ite_smul, one_smul, zero_smul,
    sum_sub_distrib, sum_ite_eq', mem_univ, if_true, add_sub_cancel]

theorem lift_e (A : Matrix I I ℂ) (i j : I) :
    a.lift A * a.E i j = a.E i j := by
  simp only [lift, add_mul, one_mul, sum_mul, smul_mul_assoc, mul_assoc, a.lCross, mul_zero,
    smul_zero, sum_const_zero, add_zero]

/-- Factorization as two commuting actions followed by a fixed map. -/
theorem factor (Z : Matrix I I ℂ) :
    mask P S W (fun i j => Z i j) = a.lift ((scale I)⁻¹ • Z) * (a.singles (fun i j => Z i j) * a.anchor) := by
  rw [a.simultaneous, anchor, mul_sum, mul_sum]
  apply Fintype.sum_congr
  intro j
  simp only [sum_add_distrib, mul_add, mul_sum, ← mul_assoc (a.singles _) (a.L j),
    ← mul_assoc (a.singles _) (a.E _ _), a.singles_l, a.singles_e,
    ← mul_assoc (a.lift _) (a.L j), a.lift_l, smul_mul_assoc, mul_smul_comm,
    ← mul_assoc (a.lift _) (a.E _ _), a.lift_e, sum_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm (scale I)⁻¹]

end Form

open Matrix

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
variable {P S : I → Matrix X X ℂ} {W : Matrix X X ℂ} (a : Form P S W)

theorem Form.multiplicities (hP : Resolution P) (i j : I) :
    (P i * gram S W j * P i).trace =
      (dim (a.E i j) : ℂ) + (dim a.Q : ℂ) / (Fintype.card I : ℂ) := by
  rw [a.corner_gram hP, trace_add, trace_smul, trace_mul_comm, a.lIso, dim_trace _ a.qIdem,
    dim_trace _ (a.eIdem i j), smul_eq_mul, div_eq_mul_inv, add_comm, mul_comm]

theorem Form.size (hP : Resolution P) :
    Fintype.card X = Fintype.card I * dim a.Q + ∑ i, ∑ j, dim (a.E i j) := by
  have h : ∀ i, (P i).trace = (dim a.Q : ℂ) + ∑ j, (dim (a.E i j) : ℂ) := by
    intro i
    rw [← a.outFull, trace_add, trace_sum, trace_mul_comm, a.lIso, dim_trace _ a.qIdem]
    congr 1
    exact Fintype.sum_congr _ _ (fun j => dim_trace _ (a.eIdem i j))
  have hh := congrArg Matrix.trace hP.total
  rw [trace_sum, trace_one] at hh
  simp only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hh
  exact_mod_cast hh.symm

variable [DecidableEq I]

/-- The scalar prefactor, normalized with the unscaled Hadamard convention. -/
noncomputable def Form.prefactor : ℂ :=
  a.anchor.det * (((scale I)⁻¹)^Fintype.card I)^dim a.Q

theorem Form.det (Z : Matrix I I ℂ) :
    (mask P S W Z).det = a.prefactor * Z.det ^ dim a.Q *
      ∏ i, ∏ j, Z i j ^ dim (a.E i j) := by
  have h1 : ∀ A : Matrix I I ℂ, (a.lift A).det = A.det ^ dim a.Q :=
    det_units a.Q a.L (fun j => star (a.L j)) a.qIdem a.lSource a.lIso a.lOrth
  have h2 : (a.singles (fun i j => Z i j)).det = ∏ i, ∏ j, Z i j ^ dim (a.E i j) := by
    have ho : ∀ u v : I × I, u ≠ v → a.E u.1 u.2 * a.E v.1 v.2 = 0 := by
      intro u v huv
      apply a.eOrth
      by_contra! h
      exact huv (Prod.ext h.1 h.2)
    rw [Form.singles, det_scales (fun u : I × I => a.E u.1 u.2)
      (fun u => a.eIdem u.1 u.2) ho (fun u => Z u.1 u.2), Fintype.prod_prod_type]
  rw [a.factor Z, det_mul, det_mul, h1, h2, det_smul, mul_pow, Form.prefactor]
  ring

/-- All three numerical conclusions and the determinant identity from
the original mask assumptions. -/
theorem hadamard_determinant {H : I → I → ℂ}
    (hP : Resolution P) (hS : Resolution S) (hH : Hadamard H)
    (hu : Permuted P S W H) (hn : 2 < Fintype.card I) :
    ∃ d : ℕ, ∃ r : I → I → ℕ, ∃ c : ℂ, c ≠ 0 ∧
      Fintype.card X = Fintype.card I * d + ∑ i, ∑ j, r i j ∧
      (∀ i j, (P i * gram S W j * P i).trace =
        (r i j : ℂ) + (d : ℂ) / (Fintype.card I : ℂ)) ∧
      ∀ Z : Matrix I I ℂ, (mask P S W Z).det = c * Z.det ^ d *
        ∏ i, ∏ j, Z i j ^ r i j := by
  obtain ⟨a⟩ := hadamard_form hP hS hH hu hn
  refine ⟨dim a.Q, (fun i j => dim (a.E i j)), a.prefactor, ?_, a.size hP,
    a.multiplicities hP, a.det⟩
  have h0 : IsU (mask P S W (Matrix.of H)) := hu (Equiv.refl I)
  have h := Matrix.det_ne_zero_of_left_inverse h0.1
  rw [a.det] at h
  intro hbad
  rw [hbad, zero_mul, zero_mul] at h
  exact h rfl

#print axioms Form.factor
#print axioms Form.det
#print axioms hadamard_determinant

end Fuglede.Blocks


