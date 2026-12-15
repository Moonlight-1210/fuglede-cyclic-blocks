import FugledeBlocks
import Mathlib.Analysis.Real.Sqrt

/-!
# Simultaneous direct sum for Hadamard masks

The two systems of partial isometries implement the changes of coordinates.
They work for every scalar matrix, including singular matrices and masks
with entries of arbitrary modulus. The algebraic version also works for
operators in infinite dimension.
-/

open Finset
namespace Fuglede.Blocks

variable {I R : Type*} [Fintype I] [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

noncomputable def scale (I : Type*) [Fintype I] : ℂ := (Real.sqrt (Fintype.card I) : ℝ)

theorem scale_star (I : Type*) [Fintype I] : star (scale I) = scale I := by
  rw [scale, Complex.star_def, Complex.conj_ofReal]

theorem scale_sq (I : Type*) [Fintype I] : scale I * scale I = Fintype.card I := by
  rw [scale, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

theorem scale_ne_zero (hn : 2 < Fintype.card I) : scale I ≠ 0 := by
  have hv : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro hz
  apply hv
  rw [← scale_sq, hz, zero_mul]

/-- Both changes of basis given by their columns of partial isometries.
The coupled summand has multiplicity space the range of Q. Its output
columns are L, its input columns T. The independent scalar summands have
multiplicity spaces the ranges of E; their output columns are the inclusions
E and the input columns V. The support, orthogonality and completeness
equations include all zero-dimensional cases. -/
structure Form (P S : I → R) (W : R) where
  Q : R
  E : I → I → R
  L : I → R
  T : I → R
  V : I → I → R
  qAdj : star Q = Q
  qIdem : Q * Q = Q
  eAdj : ∀ i j, star (E i j) = E i j
  eIdem : ∀ i j, E i j * E i j = E i j
  eOrth : ∀ i j k l, i ≠ k ∨ j ≠ l → E i j * E k l = 0
  lSource : ∀ i, L i * Q = L i
  tSource : ∀ j, T j * Q = T j
  vSource : ∀ i j, V i j * E i j = V i j
  lIso : ∀ i, star (L i) * L i = Q
  tIso : ∀ j, star (T j) * T j = Q
  vIso : ∀ i j, star (V i j) * V i j = E i j
  lOrth : ∀ i k, i ≠ k → star (L i) * L k = 0
  tOrth : ∀ j l, j ≠ l → star (T j) * T l = 0
  vOrth : ∀ i j k l, i ≠ k ∨ j ≠ l → star (V i j) * V k l = 0
  lCross : ∀ t i j, star (L t) * E i j = 0
  tCross : ∀ t i j, star (T t) * V i j = 0
  outL : ∀ i, P i * L i = L i
  outE : ∀ i j, P i * E i j = E i j
  inT : ∀ j, S j * T j = T j
  inV : ∀ i j, S j * V i j = V i j
  outFull : ∀ i, L i * star (L i) + ∑ j, E i j = P i
  inFull : ∀ j, T j * star (T j) + ∑ i, V i j * star (V i j) = S j
  corner : ∀ i j, P i * (W * S j) =
    (scale I)⁻¹ • (L i * star (T j)) + E i j * star (V i j)

variable {P S : I → R} {H : I → I → ℂ} {W : R} {Q : R} {F : I → R}

omit [StarModule ℂ R] [Algebra ℂ R] in
theorem distinct_cols (hS : Resolution S) (W : R) (j l : I) (hjl : j ≠ l) :
    W * S j * star (W * S l) = 0 := by
  rw [star_mul, hS.adj, mul_assoc, ← mul_assoc (S j), hS.orth _ _ hjl, zero_mul, mul_zero]

/-- The simultaneous normal form from one twisted isometry, a split
Gram system and a square Hadamard mask. -/
theorem Split.toForm (a : Split P (gram S W) Q F)
    (hP : Resolution P) (hS : Resolution S) (hH : Hadamard H)
    (hu : IsU (mask P S W H)) (hn : 2 < Fintype.card I) : Nonempty (Form P S W) := by
  let U := fun j => W * S j
  let E := fun i j => P i * F j
  let L := fun i => scale I • (P i * Q)
  let T := fun j => star (U j) * Q
  let V := fun i j => star (U j) * E i j
  have hEs : ∀ i j, star (E i j) = E i j := by
    intro i j
    rw [show E i j = P i * F j from rfl, star_mul, a.fAdj, hP.adj, a.comm]
  have hEm : ∀ i j k l, E i j * E k l = P i * P k * (F j * F l) := by
    intro i j k l
    unfold E
    rw [← mul_assoc, mul_assoc (P i) (F j), ← a.comm, ← mul_assoc, mul_assoc]
  have hEe : ∀ i j, E i j * E i j = E i j := by
    intro i j
    rw [hEm, hP.idem, a.fIdem]
  have hEo : ∀ i j k l, i ≠ k ∨ j ≠ l → E i j * E k l = 0 := by
    intro i j k l h
    rw [hEm]
    rcases h with h | h
    · rw [hP.orth _ _ h, zero_mul]
    · rw [a.pairwise hP hS hH hu _ _ h, mul_zero]
  have hQE : ∀ i j, Q * E i j = 0 := by
    intro i j
    unfold E
    rw [a.comm, ← mul_assoc, a.orth, zero_mul]
  have hUE : ∀ i j, U j * star (U j) * E i j = E i j := by
    intro i j
    change gram S W j * E i j = E i j
    rw [a.decomp, add_mul, hQE, zero_add]
    unfold E
    rw [a.comm, ← mul_assoc, a.fIdem]
  have hUQ : ∀ j, U j * star (U j) * Q = Q := a.common
  have hUS : ∀ j, star (U j) * U j = S j := col_iso hP hS hH hu
  have hSU : ∀ j, S j * star (U j) = star (U j) := by
    intro j
    unfold U
    rw [star_mul, hS.adj, ← mul_assoc, hS.idem]
  have hsum : ∀ j, ∑ i, E i j = F j := by
    intro j
    unfold E
    rw [← sum_mul, hP.total, one_mul]
  have hm : ∀ i j, E i j = P i * gram S W j * P i - P i * Q * P i := by
    intro i j
    unfold E
    rw [a.decomp, mul_add, add_mul, add_sub_cancel_left, a.comm, mul_assoc, hP.idem]
  have hls : ∀ i, star (L i) = scale I • (Q * P i) := by
    intro i
    unfold L
    rw [star_smul, scale_star, star_mul, a.adj, hP.adj]
  have hts : ∀ j, star (T j) = Q * U j := by
    intro j
    unfold T
    rw [star_mul, a.adj, star_star]
  have hvs : ∀ i j, star (V i j) = E i j * U j := by
    intro i j
    unfold V
    rw [star_mul, hEs, star_star]
  have htr : ∀ i, ∑ j, P i * gram S W j * P i = P i := by
    intro i
    simpa only [hH.phase, one_smul, hP.idem] using masked_rows hP hS H hu i i
  refine ⟨⟨Q,E,L,T,V,a.adj,a.idem,hEs,hEe,hEo,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    unfold L
    rw [smul_mul_assoc, mul_assoc, a.idem]
  · intro j
    unfold T
    rw [mul_assoc, a.idem]
  · intro i j
    unfold V
    rw [mul_assoc, hEe]
  · intro i
    rw [hls]
    unfold L
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, scale_sq, ← mul_assoc,
      mul_assoc Q (P i), hP.idem, a.uniform hP hS hH hu]
  · intro j
    rw [hts]
    unfold T
    rw [mul_assoc, ← mul_assoc (U j), hUQ, a.idem]
  · intro i j
    rw [hvs]
    unfold V
    rw [mul_assoc, ← mul_assoc (U j), hUE, hEe]
  · intro i k hik
    rw [hls]
    unfold L
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, mul_assoc Q (P i), hP.orth _ _ hik,
      mul_zero, zero_mul, smul_zero, smul_zero]
  · intro j l hjl
    rw [hts]
    unfold T
    rw [mul_assoc, ← mul_assoc (U j), show U j * star (U l) = 0 from distinct_cols hS W j l hjl,
      zero_mul, mul_zero]
  · intro i j k l h
    rw [hvs]
    unfold V
    rw [mul_assoc, ← mul_assoc (U j)]
    by_cases hj : j = l
    · subst l
      rw [hUE, hEo _ _ _ _ h]
    · rw [show U j * star (U l) = 0 from distinct_cols hS W j l hj, zero_mul, mul_zero]
  · intro t i j
    rw [hls, smul_mul_assoc]
    unfold E
    rw [a.comm, ← mul_assoc, mul_assoc Q (P t), a.comm, ← mul_assoc, a.orth, zero_mul,
      zero_mul, smul_zero]
  · intro t i j
    rw [hts]
    unfold V
    rw [mul_assoc, ← mul_assoc (U t)]
    by_cases ht : t = j
    · subst t
      rw [hUE, hQE]
    · rw [show U t * star (U j) = 0 from distinct_cols hS W t j ht, zero_mul, mul_zero]
  · intro i
    unfold L
    rw [mul_smul_comm, ← mul_assoc, hP.idem]
  · intro i j
    unfold E
    rw [← mul_assoc, hP.idem]
  · intro j
    unfold T
    rw [← mul_assoc, hSU]
  · intro i j
    unfold V
    rw [← mul_assoc, hSU]
  · intro i
    rw [hls]
    unfold L
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, scale_sq, ← mul_assoc, mul_assoc (P i),
      a.idem, Nat.cast_smul_eq_nsmul]
    simp only [hm, sum_sub_distrib, htr, sum_const, card_univ]
    abel
  · intro j
    simp only [hts, hvs]
    unfold T V
    simp only [← mul_assoc, mul_assoc (star (U j)) Q Q, a.idem,
      mul_assoc (star (U j)) (E _ _) (E _ _), hEe]
    rw [← sum_mul, ← mul_sum, hsum, ← add_mul, ← mul_add, ← a.decomp]
    change star (U j) * (U j * star (U j)) * U j = S j
    rw [← mul_assoc (star (U j)) (U j) (star (U j)), hUS, hSU, hUS]
  · intro i j
    rw [hts, hvs]
    unfold L
    rw [smul_mul_assoc, inv_smul_smul₀ (scale_ne_zero hn), ← mul_assoc (P i * Q) Q (U j), mul_assoc (P i) Q Q,
      a.idem, ← mul_assoc (E i j), hEe]
    change P i * U j = P i * Q * U j + P i * F j * U j
    rw [← add_mul, ← mul_add, ← a.decomp]
    change P i * U j = P i * (U j * star (U j)) * U j
    rw [mul_assoc (P i) _ (U j), mul_assoc (U j) (star (U j)) (U j), hUS]
    unfold U
    rw [mul_assoc W, hS.idem]



/-- Full constructive Hadamard rigidity, with no additional hypotheses
about the phases or Gram matrices. -/
theorem hadamard_form [Algebra ℚ R]
    (hP : Resolution P) (hS : Resolution S) (hH : Hadamard H)
    (hu : Permuted P S W H) (hn : 2 < Fintype.card I) : Nonempty (Form P S W) := by
  obtain ⟨Q,F,h⟩ := split_gram hP hS hH hu hn
  exact h.toForm hP hS hH (hu (Equiv.refl I)) hn

namespace Form

variable (a : Form P S W)

omit [StarModule ℂ R] in
/-- Exact identity at every mask in one pair of orthogonal frames. -/
theorem simultaneous (Z : I → I → ℂ) :
    mask P S W Z =
      ∑ j, ∑ i, ((Z i j / scale I) • (a.L i * star (a.T j)) +
        Z i j • (a.E i j * star (a.V i j))) := by
  unfold mask
  apply Fintype.sum_congr
  intro j
  rw [diag, sum_mul]
  apply Fintype.sum_congr
  intro i
  rw [smul_mul_assoc, a.corner, smul_add, smul_smul, div_eq_mul_inv]

omit [StarModule ℂ R] in
theorem vCross (i j t : I) : star (a.V i j) * a.T t = 0 := by
  have h := congrArg star (a.tCross t i j)
  rwa [star_mul, star_star, star_zero] at h

omit [StarModule ℂ R] in
theorem eCross (i j t : I) : a.E i j * a.L t = 0 := by
  have h := congrArg star (a.lCross t i j)
  rwa [star_mul, a.eAdj, star_star, star_zero] at h

omit [StarModule ℂ R] in
theorem coupled (Z : I → I → ℂ) (j : I) :
    mask P S W Z * a.T j = ∑ i, (Z i j / scale I) • a.L i := by
  rw [a.simultaneous, sum_mul, Fintype.sum_eq_single j]
  · simp only [sum_mul, add_mul, smul_mul_assoc, mul_assoc, a.tIso, a.vCross, a.lSource,
      mul_zero, smul_zero, add_zero]
  · intro k hk
    simp only [sum_mul, add_mul, smul_mul_assoc, mul_assoc, a.tOrth _ _ hk, a.vCross,
      mul_zero, smul_zero, add_zero, sum_const_zero]

omit [StarModule ℂ R] in
theorem scalar (Z : I → I → ℂ) (i j : I) :
    mask P S W Z * a.V i j = Z i j • a.E i j := by
  rw [a.simultaneous, sum_mul, Fintype.sum_eq_single j]
  · rw [sum_mul, Fintype.sum_eq_single i]
    · rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, a.tCross, a.vIso,
        a.eIdem, mul_zero, smul_zero, zero_add]
    · intro k hk
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, a.tCross,
        a.vOrth _ _ _ _ (Or.inl hk), mul_zero, mul_zero, smul_zero, smul_zero, add_zero]
  · intro l hl
    rw [sum_mul]
    apply sum_eq_zero
    intro k _
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, a.tCross,
      a.vOrth _ _ _ _ (Or.inr hl), mul_zero, mul_zero, smul_zero, smul_zero, add_zero]




theorem corner_gram (hP : Resolution P) (i j : I) :
    P i * gram S W j * P i =
      (Fintype.card I : ℂ)⁻¹ • (a.L i * star (a.L i)) + a.E i j := by
  have hp : P i * gram S W j * P i =
      P i * (W * S j) * star (P i * (W * S j)) := by
    rw [gram, star_mul (P i), hP.adj]
    simp only [mul_assoc]
  rw [hp, a.corner, star_add, star_smul, star_inv₀, scale_star, star_mul, star_mul,
    star_star, star_star, a.eAdj, add_mul, mul_add, mul_add]
  have hq : a.Q * star (a.L i) = star (a.L i) := by
    have h := congrArg star (a.lSource i)
    rwa [star_mul, a.qAdj] at h
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_inv, scale_sq,
    mul_assoc, ← mul_assoc (star (a.T j)) (a.T j), ← mul_assoc (star (a.T j)) (a.V i j),
    ← mul_assoc (star (a.V i j)) (a.T j), ← mul_assoc (star (a.V i j)) (a.V i j),
    a.tIso, a.tCross, a.vCross, a.vIso, a.eIdem, hq, mul_zero, zero_mul, smul_zero,
    add_zero, zero_add]

end Form

#print axioms hadamard_form
#print axioms Form.simultaneous
#print axioms Form.coupled
#print axioms Form.scalar
#print axioms Form.corner_gram

end Fuglede.Blocks

