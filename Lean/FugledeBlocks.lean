import Fuglede
import Mathlib.Algebra.Star.Rat
import Mathlib.Algebra.Star.BigOperators

/-!
# Block Hadamard masks in complex star algebras

All operators lie in one ring. In a matrix application, input and output
spaces are identified arbitrarily once. No positivity or dimension argument
is used. A resolution may contain zero projections.
-/

open Finset
namespace Fuglede.Blocks

variable {I R : Type*} [Fintype I] [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

structure Resolution (P : I → R) : Prop where
  adj : ∀ i, star (P i) = P i
  idem : ∀ i, P i * P i = P i
  orth : ∀ i t, i ≠ t → P i * P t = 0
  total : ∑ i, P i = 1

structure Hadamard (H : I → I → ℂ) : Prop where
  phase : ∀ i j, H i j * star (H i j) = 1
  rows : ∀ i t, i ≠ t → ∑ j, H i j * star (H t j) = 0

def IsU (V : R) : Prop := star V * V = 1 ∧ V * star V = 1

def diag (P : I → R) (z : I → ℂ) : R := ∑ i, z i • P i

def mask (P S : I → R) (W : R) (Z : I → I → ℂ) : R :=
  ∑ j, diag P (fun i => Z i j) * (W * S j)

variable {P S : I → R} {H : I → I → ℂ} {W : R}

omit [StarModule ℂ R] in
theorem Resolution.diag_left (hP : Resolution P) (z : I → ℂ) (i : I) :
    P i * diag P z = z i • P i := by
  rw [diag, mul_sum, Fintype.sum_eq_single i]
  · rw [mul_smul_comm, hP.idem]
  · intro x hx
    rw [mul_smul_comm, hP.orth _ _ hx.symm, smul_zero]

omit [StarModule ℂ R] in
theorem Resolution.diag_right (hP : Resolution P) (z : I → ℂ) (i : I) :
    diag P z * P i = z i • P i := by
  rw [diag, sum_mul, Fintype.sum_eq_single i]
  · rw [smul_mul_assoc, hP.idem]
  · intro x hx
    rw [smul_mul_assoc, hP.orth _ _ hx, smul_zero]

theorem Resolution.diag_star (hP : Resolution P) (z : I → ℂ) :
    star (diag P z) = diag P (fun i => star (z i)) := by
  simp only [diag, star_sum, star_smul, hP.adj]

omit [StarModule ℂ R] in
theorem Resolution.diag_mul (hP : Resolution P) (z w : I → ℂ) :
    diag P z * diag P w = diag P (fun i => z i * w i) := by
  conv_lhs => rhs; unfold diag
  rw [mul_sum]
  simp only [mul_smul_comm, hP.diag_right, smul_smul, mul_comm (w _) (z _)]
  rfl

theorem Resolution.phase_unitary (hP : Resolution P) (z : I → ℂ)
    (hz : ∀ i, z i * star (z i) = 1) : IsU (diag P z) := by
  have hz' (i) : star (z i) * z i = 1 := by rw [mul_comm, hz]
  rw [IsU, hP.diag_star, hP.diag_mul, hP.diag_mul]
  simp only [hz, hz', diag, one_smul, hP.total, and_self]

omit [StarModule ℂ R] in
theorem Resolution.mask_col (hS : Resolution S) (P : I → R) (W : R)
    (Z : I → I → ℂ) (j : I) :
    mask P S W Z * S j = diag P (fun i => Z i j) * (W * S j) := by
  rw [mask, sum_mul, Fintype.sum_eq_single j]
  · rw [mul_assoc, mul_assoc, hS.idem]
  · intro x hx
    rw [mul_assoc, mul_assoc, hS.orth _ _ hx, mul_zero, mul_zero]

omit [StarModule ℂ R] in
theorem mask_corner (hP : Resolution P) (hS : Resolution S) (W : R)
    (Z : I → I → ℂ) (i j : I) :
    P i * (mask P S W Z * S j) = Z i j • (P i * (W * S j)) := by
  rw [hS.mask_col, ← mul_assoc, hP.diag_left, smul_mul_assoc]

/-- Gram projection of a dephased column group. -/
def gram (S : I → R) (W : R) (j : I) : R := (W * S j) * star (W * S j)

omit [StarModule ℂ R] [Algebra ℂ R] [Fintype I] in
theorem gram_star (S : I → R) (W : R) (j : I) :
    star (gram S W j) = gram S W j := by rw [gram, star_mul, star_star]

theorem col_iso (hP : Resolution P) (hS : Resolution S) (hH : Hadamard H)
    (hu : IsU (mask P S W H)) (j : I) :
    star (W * S j) * (W * S j) = S j := by
  let M := mask P S W H
  have h : star (M * S j) * (M * S j) = S j := by
    rw [star_mul, hS.adj, mul_assoc, ← mul_assoc (star M), show star M * M = 1 from hu.1,
      one_mul, hS.idem]
  have hd := hP.phase_unitary (fun i => H i j) (fun i => hH.phase i j)
  unfold M at h
  rwa [hS.mask_col, star_mul, mul_assoc, ← mul_assoc (star (diag P _)), hd.1, one_mul] at h

theorem masked_rows (hP : Resolution P) (hS : Resolution S) (Z : I → I → ℂ)
    (hu : IsU (mask P S W Z)) (i t : I) :
    ∑ j, (Z i j * star (Z t j)) • (P i * gram S W j * P t) = P i * P t := by
  let M := mask P S W Z
  calc
    _ = ∑ j, (P i * (M * S j)) * star (P t * (M * S j)) := by
      apply Fintype.sum_congr
      intro j
      unfold M
      rw [mask_corner hP hS, mask_corner hP hS, star_smul, smul_mul_assoc,
        mul_smul_comm, smul_smul, star_mul, hP.adj, gram]
      simp only [mul_assoc]
    _ = ∑ j, P i * (M * (S j * (star M * P t))) := by
      apply Fintype.sum_congr
      intro j
      rw [star_mul, hP.adj, star_mul, hS.adj]
      simp only [mul_assoc, ← mul_assoc (S j) (S j), hS.idem]
    _ = _ := by
      rw [← mul_sum, ← mul_sum, ← sum_mul, hS.total, one_mul, ← mul_assoc M,
        show M * star M = 1 from hu.2, one_mul]

/-- Permutation comparison from the original file, now used at the uncompressed level. -/
private theorem perm_constant {J : Type*} [Fintype J] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (w : J → ℂ) (T : J → M)
    (h : ∀ σ : Equiv.Perm J, ∑ j, w (σ j) • T j = 0)
    (hne : ∃ i j, w i ≠ w j) :
    ∀ i j, T i = T j := by
  classical
  have diff : ∀ i j, w i ≠ w j → T i = T j := by
    intro i j hne'
    have hij : j ≠ i := fun hj => hne' (by rw [hj])
    let s := (univ : Finset J).erase i
    have hj : j ∈ s := mem_erase.mpr ⟨hij,mem_univ j⟩
    have hh (σ : Equiv.Perm J) :
        (∑ k ∈ s.erase j, w (σ k) • T k) + w (σ j) • T j + w (σ i) • T i = 0 := by
      rw [sum_erase_add _ (fun k => w (σ k) • T k) hj]
      unfold s
      rw [sum_erase_add _ (fun k => w (σ k) • T k) (mem_univ i),h]
    have h1 := hh (Equiv.refl J)
    have h2 := hh (Equiv.swap i j)
    have hs : ∑ k ∈ s.erase j, w (Equiv.swap i j k) • T k =
        ∑ k ∈ s.erase j, w k • T k := by
      refine sum_congr rfl ?_
      intro k hk
      rw [Equiv.swap_apply_of_ne_of_ne
        (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
    simp only [Equiv.refl_apply] at h1
    rw [hs,Equiv.swap_apply_left,Equiv.swap_apply_right] at h2
    have ht : (w i - w j) • (T i - T j) = 0 := by
      calc
        _ = ((∑ k ∈ s.erase j, w k • T k) + w j • T j + w i • T i)
          - ((∑ k ∈ s.erase j, w k • T k) + w i • T j + w j • T i) := by
            rw [sub_smul,smul_sub,smul_sub]; abel
        _ = _ := by rw [h1,h2,sub_self]
    have hz := congrArg (fun x : M => (w i - w j)⁻¹ • x) ht
    simpa [smul_smul,sub_ne_zero.mpr hne',sub_eq_zero] using hz
  obtain ⟨a,b,hab⟩ := hne
  have ha : ∀ i, T i = T a := by
    intro i
    by_cases hi : w i = w a
    · exact (diff i b (by rwa [hi])).trans (diff a b hab).symm
    · exact diff i a hi
  exact fun i j => (ha i).trans (ha j).symm



theorem Hadamard.separate (hH : Hadamard H) (i t : I) (hit : i ≠ t) :
    ∃ j k, H i j * star (H t j) ≠ H i k * star (H t k) := by
  have hn : (Fintype.card I : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  by_contra! h
  have hh := hH.rows i t hit
  rw [Fintype.sum_congr _ (fun _ => H i i * star (H t i)) (fun j => h j i),
    sum_const, card_univ, nsmul_eq_mul] at hh
  have hi : H i i ≠ 0 := left_ne_zero_of_mul_eq_one (hH.phase i i)
  have ht : star (H t i) ≠ 0 := right_ne_zero_of_mul_eq_one (hH.phase t i)
  exact mul_ne_zero hn (mul_ne_zero hi ht) hh

def Permuted (P S : I → R) (W : R) (H : I → I → ℂ) : Prop :=
  ∀ σ : Equiv.Perm I, IsU (mask P S W (fun i j => H i (σ j)))

/-- A common self-adjoint off-diagonal part, simultaneous in all row groups. -/
theorem shared (hP : Resolution P) (hS : Resolution S) (hH : Hadamard H)
    (hu : Permuted P S W H) (hn : 2 < Fintype.card I) :
    ∃ C : R, ∃ D : I → R,
      star C = C ∧ (∀ j, star (D j) = D j) ∧
      (∀ j i, P i * D j = D j * P i) ∧ (∀ i, P i * C * P i = 0) ∧
      (∑ j, D j = 1) ∧ (∀ j, D j + C = gram S W j) ∧
      (∀ j, (D j + C) * (D j + C) = D j + C) := by
  classical
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  let G := gram S W
  have hg : ∀ j, star (G j) = G j := gram_star S W
  have hu0 : IsU (mask P S W H) := hu (Equiv.refl I)
  have off : ∀ t i, t ≠ i → ∀ j k, P t * G j * P i = P t * G k * P i := by
    intro t i hti
    apply perm_constant (fun j => H t j * star (H i j))
    · intro σ
      exact (masked_rows hP hS _ (hu σ) t i).trans (hP.orth _ _ hti)
    · exact hH.separate t i hti
  have hd : ∀ i, ∑ j, P i * G j * P i = P i := by
    intro i
    simpa only [hH.phase, one_smul, hP.idem] using masked_rows hP hS H hu0 i i
  let D := fun j => ∑ i, P i * G j * P i
  let C := G b - D b
  have ha : ∀ j, star (D j) = D j := by
    intro j
    simp only [D, star_sum, star_mul, hP.adj, hg, mul_assoc]
  have hl : ∀ j i, P i * D j = P i * G j * P i := by
    intro j i
    unfold D
    rw [mul_sum, Fintype.sum_eq_single i]
    · rw [← mul_assoc, ← mul_assoc, hP.idem]
    · intro x hx
      rw [← mul_assoc, ← mul_assoc, hP.orth _ _ hx.symm, zero_mul, zero_mul]
  have hc : ∀ j, D j + C = G j := by
    intro j
    have hz : G j - D j = C := by
      calc
        _ = (∑ i, P i) * (G j - D j) * (∑ t, P t) := by rw [hP.total, one_mul, mul_one]
        _ = (∑ i, P i) * C * (∑ t, P t) := by
          simp only [sum_mul, mul_sum]
          apply Fintype.sum_congr
          intro t
          apply Fintype.sum_congr
          intro i
          unfold C
          rw [mul_sub, sub_mul, mul_sub, sub_mul, hl, hl]
          by_cases h : i = t
          · subst t
            rw [mul_assoc (P i * G j), mul_assoc (P i * G b), hP.idem, sub_self, sub_self]
          · rw [mul_assoc (P i * G j), mul_assoc (P i * G b), hP.orth _ _ h,
              mul_zero, mul_zero, off _ _ h j b]
        _ = C := by rw [hP.total, one_mul, mul_one]
    rw [← hz]
    abel
  refine ⟨C, D, ?_, ha, ?_, ?_, ?_, hc, ?_⟩
  · rw [show C = G b - D b from rfl, star_sub, hg, ha]
  · intro j i
    have h := congrArg star (hl j i)
    rw [star_mul, star_mul, star_mul, ha, hP.adj, hg, ← mul_assoc] at h
    exact (hl j i).trans h.symm
  · intro i
    unfold C
    rw [mul_sub, sub_mul, hl, mul_assoc (P i * G b), hP.idem, sub_self]
  · unfold D
    rw [sum_comm]
    simp only [hd, hP.total]
  · intro j
    rw [hc]
    unfold G gram
    rw [← mul_assoc, mul_assoc (W * S j) (star _), col_iso hP hS hH hu0,
      mul_assoc W, hS.idem]


/-- The common range and its uncoupled complements. -/
structure Split (P G : I → R) (Q : R) (F : I → R) : Prop where
  adj : star Q = Q
  idem : Q * Q = Q
  common : ∀ j, G j * Q = Q
  common' : ∀ j, Q * G j = Q
  fAdj : ∀ j, star (F j) = F j
  fIdem : ∀ j, F j * F j = F j
  orth : ∀ j, Q * F j = 0
  orth' : ∀ j, F j * Q = 0
  comm : ∀ j i, P i * F j = F j * P i
  decomp : ∀ j, G j = Q + F j

section
variable [Algebra ℚ R]

/-- An explicit range formula, with no appeal to positivity. -/
theorem split_gram (hP : Resolution P) (hS : Resolution S) (hH : Hadamard H)
    (hu : Permuted P S W H) (hn : 2 < Fintype.card I) :
    ∃ Q : R, ∃ F : I → R, Split P (gram S W) Q F := by
  obtain ⟨C,D,hCa,hDa,hD,hC,hSum,hG,hId⟩ := shared hP hS hH hu hn
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  let G := gram S W
  let q := (Fintype.card I : ℚ)⁻¹
  have hn' : 2 < (Fintype.card I : ℚ) := by exact_mod_cast hn
  have hnq : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    unfold q
    intro h
    have := inv_eq_one.mp h.symm
    linarith
  have hdc : ∀ j, D j * C = q • C ∧ C * D j = q • C :=
    central_compression P D C hn hP.total hP.idem hD hC hSum hId
  have hgg : ∀ j, G j * G j = G j := by
    intro j
    unfold G
    rw [← hG, hId]
  have hgc : ∀ j, G j * C = q • C + C*C := by
    intro j
    unfold G
    rw [← hG, add_mul, (hdc j).1]
  let Q := (1-q)⁻¹ • (G b * C)
  let F := fun j => G j - Q
  have hQ : ∀ j, Q = (1-q)⁻¹ • (G j * C) := by
    intro j
    unfold Q
    rw [hgc, hgc]
  have hQa : star Q = Q := by
    unfold Q
    rw [hgc, star_smul, star_trivial, star_add, star_mul, star_smul, star_trivial, hCa]
  have hGQ : ∀ j, G j * Q = Q := by
    intro j
    rw [hQ j, mul_smul_comm, ← mul_assoc, hgg]
  have hQG : ∀ j, Q * G j = Q := by
    intro j
    have h := congrArg star (hGQ j)
    rw [star_mul, hQa, show star (G j) = G j from gram_star S W j] at h
    exact h
  have hDQ : ∀ j, D j * Q = q • Q := by
    intro j
    unfold Q
    rw [hgc, mul_smul_comm, mul_add, mul_smul_comm, (hdc j).1, ← mul_assoc, (hdc j).1,
      smul_mul_assoc, ← smul_add, smul_comm]
  have hCQ : C * Q = (1-q) • Q := by
    have h := hGQ b
    unfold G at h
    rw [← hG, add_mul, hDQ] at h
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq' h
  have hQQ : Q * Q = Q := by
    conv_lhs => lhs; rw [hQ b]
    rw [smul_mul_assoc, mul_assoc, hCQ, mul_smul_comm, hGQ, smul_smul, inv_mul_cancel₀ hnq,
      one_smul]
  have hK : Q = C + (1-q)⁻¹ • (D b - D b * D b) := by
    have ht : G b * C = (1-q) • C + (D b - D b * D b) := by
      have h := hId b
      rw [mul_add, add_mul (D b) C (D b), (hdc b).2] at h
      unfold G
      rw [← hG, sub_smul, one_smul]
      calc
        _ = (D b * D b + q • C + (D b + C) * C) - (D b * D b + q • C) := by abel
        _ = _ := by rw [h]; abel
    unfold Q
    rw [ht, smul_add, smul_smul, inv_mul_cancel₀ hnq, one_smul]
  refine ⟨Q, F, hQa, hQQ, hGQ, hQG, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    unfold F
    rw [star_sub, hQa, show star (G j) = G j from gram_star S W j]
  · intro j
    unfold F
    rw [sub_mul, mul_sub, mul_sub, hgg, hGQ, hQG, hQQ, sub_self, sub_zero]
  · intro j
    unfold F
    rw [mul_sub, hQG, hQQ, sub_self]
  · intro j
    unfold F
    rw [sub_mul, hGQ, hQQ, sub_self]
  · intro j i
    have hfj : F j = D j - (1-q)⁻¹ • (D b - D b * D b) := by
      unfold F G
      rw [hK, ← hG]
      abel
    rw [hfj, mul_sub, sub_mul, hD, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      hD, ← mul_assoc (P i), hD, mul_assoc (D b) (P i), hD, mul_assoc]
  · intro j
    change G j = Q + (G j - Q)
    abel

end


variable {Q : R} {F : I → R}

omit [StarModule ℂ R] in
/-- Orthogonality of the original twisted columns transported to range projections. -/
theorem twisted_orth (hS : Resolution S) (hu : IsU (mask P S W H)) (j k : I) (h : j ≠ k) :
    gram S W j * (star (diag P (fun i => H i j)) * diag P (fun i => H i k)) *
      gram S W k = 0 := by
  let M := mask P S W H
  have ht : star (M * S j) * (M * S k) = 0 := by
    rw [star_mul, hS.adj, mul_assoc, ← mul_assoc (star M), show star M * M = 1 from hu.1,
      one_mul, hS.orth j k h]
  unfold M at ht
  rw [hS.mask_col, hS.mask_col, star_mul] at ht
  have ht' := congrArg (fun x => (W * S j) * x * star (W * S k)) ht
  simp only [mul_assoc, mul_zero, zero_mul] at ht'
  simp only [gram, mul_assoc]
  exact ht'

omit [StarModule ℂ R] in
theorem Split.diag_comm {G : I → R} (h : Split P G Q F) (j : I) (z : I → ℂ) :
    diag P z * F j = F j * diag P z := by
  simp only [diag, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, h.comm]

theorem Split.pairwise (a : Split P (gram S W) Q F)
    (hP : Resolution P) (hS : Resolution S) (hH : Hadamard H)
    (hu : IsU (mask P S W H)) (j k : I) (h : j ≠ k) : F j * F k = 0 := by
  let B := fun t => diag P (fun i => H i t)
  have hb : ∀ t, IsU (B t) := fun t => hP.phase_unitary _ (fun i => hH.phase i t)
  have hf : F j * (star (B j) * B k) * F k = 0 := by
    have h1 : F j * gram S W j = F j := by rw [a.decomp, mul_add, a.orth', a.fIdem, zero_add]
    have h2 : gram S W k * F k = F k := by rw [a.decomp, add_mul, a.orth, a.fIdem, zero_add]
    have ht := congrArg (fun x => F j * x * F k) (twisted_orth hS hu j k h)
    
    rw [← mul_assoc, ← mul_assoc, h1, mul_assoc, h2, mul_zero, zero_mul] at ht
    exact ht
  have hcomm : F j * star (B j) = star (B j) * F j := by
    unfold B
    rw [hP.diag_star, a.diag_comm]
  have hcomm' : B k * F k = F k * B k := a.diag_comm k _
  rw [← mul_assoc, hcomm, mul_assoc _ (B k), hcomm', ← mul_assoc] at hf
  have ht := congrArg (fun x => B j * x * star (B k)) hf
  
  rwa [← mul_assoc, ← mul_assoc, ← mul_assoc, (hb j).2, one_mul, mul_assoc, (hb k).2,
    mul_one, mul_zero, zero_mul] at ht

theorem Split.coupled_gram [DecidableEq I] (a : Split P (gram S W) Q F)
    (hP : Resolution P) (hS : Resolution S) (hH : Hadamard H)
    (hu : IsU (mask P S W H)) (j k : I) :
    ∑ i, (star (H i j) * H i k) • (Q * P i * Q) = if j = k then Q else 0 := by
  by_cases h : j = k
  · subst k
    have ht : ∀ i, star (H i j) * (H i j) = 1 := by intro i; rw [mul_comm, hH.phase]
    simp only [ht, one_smul, if_true, ← sum_mul, ← mul_sum, hP.total, mul_one, a.idem]
  · rw [if_neg h]
    have ht := congrArg (fun x => Q * x * Q) (twisted_orth hS hu j k h)
    
    rw [← mul_assoc, ← mul_assoc, a.common', mul_assoc, a.common, mul_zero, zero_mul,
      hP.diag_star, hP.diag_mul] at ht
    simpa only [diag, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc] using ht

/-- Fourier inversion for algebra-valued diagonal coefficients. In particular,
the coupled copies have equal rank without any rank or trace hypothesis. -/
theorem Split.uniform (a : Split P (gram S W) Q F)
    (hP : Resolution P) (hS : Resolution S) (hH : Hadamard H)
    (hu : IsU (mask P S W H)) (i : I) :
    (Fintype.card I : ℂ) • (Q * P i * Q) = Q := by
  classical
  let T := fun t => Q * P t * Q
  have hn : star (H i i) ≠ 0 := right_ne_zero_of_mul_eq_one (hH.phase i i)
  have hl : star (H i i) • Q = ∑ t, (star (H t i) * (∑ k, H t k * star (H i k))) • T t := by
    calc
      _ = ∑ k, star (H i k) • (if i = k then Q else 0) := by
        simp only [smul_ite, smul_zero, sum_ite_eq, mem_univ, if_true]
      _ = ∑ k, star (H i k) • (∑ t, (star (H t i) * H t k) • T t) := by
        apply Fintype.sum_congr
        intro k
        rw [a.coupled_gram hP hS hH hu]
      _ = _ := by
        simp only [smul_sum, smul_smul, mul_sum, sum_smul]
        rw [sum_comm]
        apply Fintype.sum_congr
        intro t
        apply Fintype.sum_congr
        intro k
        rw [mul_comm (star (H i k)), mul_assoc]
  rw [Fintype.sum_eq_single i] at hl
  · have he : ∑ k, H i k * star (H i k) = (Fintype.card I : ℂ) := by
      simp only [hH.phase, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [he, mul_smul] at hl
    have ht := congrArg (fun x : R => (star (H i i))⁻¹ • x) hl.symm
    simpa only [inv_smul_smul₀ hn] using ht
  · intro t ht
    rw [hH.rows t i ht, mul_zero, zero_smul]



#print axioms split_gram
#print axioms Split.uniform

end Fuglede.Blocks

