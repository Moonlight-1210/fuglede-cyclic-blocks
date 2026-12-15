import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Data.Finset.Erase
import Mathlib.GroupTheory.Perm.Basic

open Finset
namespace Fuglede
variable {R : Type*} [Ring R] [Algebra ℚ R]
variable {J : Type*} [Fintype J]


/-! Dephased projections and the coupled summand.
 We work over arbitrary unital rational algebras. No commutativity of R is used. -/

private theorem cancel {q : ℚ} {X Y : R} (hq : q ≠ 0) (h : q • X = q • Y) :
    X = Y := by
  have h' := congrArg (fun x : R => q⁻¹ • x) h
  simpa [smul_smul, hq] using h'

omit [Algebra ℚ R] in
private theorem anticomm {X C : R} (h : X*C + C*X = 0) :
    X * (C*C) = (C*C) * X := by
  have ha : X*C = -(C*X) := eq_neg_of_add_eq_zero_left h
  calc
    _ = (X*C)*C := (mul_assoc _ _ _).symm
    _ = - (C * (X*C)) := by rw [show (X*C)*C = -(C*X)*C by rw [ha], neg_mul, mul_assoc]
    _ = _ := by rw [ha, mul_neg, neg_neg, mul_assoc]

private theorem joint_scalar (D C : R) (q : ℚ)
    (hq : 1 - 2*q ≠ 0)
    (hC : C*C = D - D*D + (1-2*q) • C)
    (hD : D*C + C*D = (2*q) • C) :
    D*C = q • C ∧ C*D = q • C := by
  let X := D - q • (1:R)
  have hX : X*C + C*X = 0 := by
    dsimp [X]
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    calc
      _ = (D*C + C*D) - (2*q) • C := by module
      _ = 0 := sub_eq_zero.mpr hD
  have hK : X*(D - D*D) = (D - D*D)*X := by
    dsimp [X]
    rw [sub_mul, mul_sub (D-D*D),smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    noncomm_ring
  have hcomm : X*C = C*X := by
    apply cancel hq
    have h := anticomm hX
    rw [hC, mul_add, add_mul, hK,mul_smul_comm,smul_mul_assoc] at h
    exact add_left_cancel h
  have hzero : X*C = 0 := by
    apply cancel (show (2:ℚ) ≠ 0 by norm_num)
    rw [smul_zero, two_smul]
    rwa [← hcomm] at hX
  have hzero' := hcomm.symm.trans hzero
  dsimp [X] at hzero hzero'
  rw [sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at hzero
  rw [mul_sub,mul_smul_comm,mul_one,sub_eq_zero] at hzero'
  exact ⟨hzero,hzero'⟩

private theorem shared_anticommutator (D : J → R) (C K : R)
    (hs : ∑ j, D j = 1)
    (hid : ∀ j, (D j + C)*(D j + C) = D j + C)
    (hk : ∀ j, D j - D j*D j = K)
    (hn : (Fintype.card J : ℚ) ≠ 0) :
    ∀ j, D j*C + C*D j = (2*(Fintype.card J : ℚ)⁻¹) • C := by
  have ht : ∀ j, D j*C + C*D j = K + C - C*C := by
    intro j
    have hi := hid j
    rw [add_mul,mul_add,mul_add] at hi
    rw [← hk j]
    calc
      _ = (D j*D j + D j*C + (C*D j + C*C)) - D j*D j - C*C := by abel
      _ = _ := by rw [hi]; abel
  have hh : (2:ℚ) • C = (Fintype.card J : ℚ) • (K + C - C*C) := by
    have h := Fintype.sum_congr _ _ ht
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, hs, one_mul, mul_one,
      sum_const, card_univ] at h
    rwa [two_smul, Nat.cast_smul_eq_nsmul]
  intro j
  rw [ht]
  apply cancel hn
  rw [smul_smul,← hh]
  congr 1
  field_simp


variable {I : Type*} [Fintype I]

omit [Algebra ℚ R] in
/-- Off-diagonal-free operators can be tested by commuting with a resolution
of the identity. They are determined by their diagonal blocks. -/
theorem pinch (P : I → R) (T : R)
    (hs : ∑ i, P i = 1) (hi : ∀ i, P i*P i = P i)
    (ht : ∀ i, P i*T = T*P i) :
    ∑ i, P i*T*P i = T := by
  calc
    _ = ∑ i, T*P i := Fintype.sum_congr _ _ (by
      intro i
      rw [ht i, mul_assoc, hi i])
    _ = _ := by rw [← mul_sum, hs, mul_one]

omit [Algebra ℚ R] in
theorem shared_defect (P : I → R) (D C : R)
    (hs : ∑ i, P i = 1) (hi : ∀ i, P i*P i = P i)
    (hd : ∀ i, P i*D = D*P i) (hc : ∀ i, P i*C*P i = 0)
    (hid : (D+C)*(D+C) = D+C) :
    D - D*D = ∑ i, P i*(C*C)*P i := by
  rw [← pinch P (D - D*D) hs hi (by
    intro i
    rw [mul_sub,sub_mul,hd i,← mul_assoc (P i), hd i,mul_assoc D (P i), hd i, mul_assoc])]
  refine Fintype.sum_congr _ _ ?_
  intro i
  have hm := congrArg (fun x => P i*x*P i) hid
  change P i*((D+C)*(D+C))*P i = P i*(D+C)*P i at hm
  have ha : P i*(D*C)*P i = 0 := by
    rw [← mul_assoc,hd i,mul_assoc, mul_assoc D, ← mul_assoc (P i), hc i,mul_zero]
  have hb : P i*(C*D)*P i = 0 := by
    rw [mul_assoc, mul_assoc C, ← hd i, ← mul_assoc C, ← mul_assoc, ← mul_assoc, hc i, zero_mul]
  simp only [mul_add, add_mul, ha, hb, hc i, add_zero, zero_add] at hm
  rw [mul_sub,sub_mul, ← hm]
  abel

/-- The noncommutative rigidity identity for three or more column classes. -/
theorem central_compression (P : I → R) (D : J → R) (C : R)
    (hn : 2 < Fintype.card J)
    (hs : ∑ i, P i = 1) (hi : ∀ i, P i*P i = P i)
    (hd : ∀ j i, P i*D j = D j*P i) (hc : ∀ i, P i*C*P i = 0)
    (ht : ∑ j, D j = 1)
    (hid : ∀ j, (D j + C)*(D j + C) = D j + C) :
    ∀ j, D j*C = (Fintype.card J : ℚ)⁻¹ • C ∧
         C*D j = (Fintype.card J : ℚ)⁻¹ • C := by
  have hN : 2 < (Fintype.card J : ℚ) := by exact_mod_cast hn
  have hn0 : (Fintype.card J : ℚ) ≠ 0 := by linarith
  have hk := fun j => shared_defect P (D j) C hs hi (hd j) hc (hid j)
  have hh := shared_anticommutator D C _ ht hid hk hn0
  intro j
  apply joint_scalar _ _ _ _ _ (hh j)
  · intro hf
    field_simp at hf
    linarith
  · have hi' := hid j
    rw [add_mul,mul_add,mul_add] at hi'
    calc
      C*C = (D j + C) - D j*D j - (D j*C + C*D j) := by rw [← hi']; abel
      _ = _ := by rw [hh j]; module


/-- Each diagonal piece is an idempotent plus the same scaled idempotent.
 The two summands annihilate one another on both sides. -/
private theorem split_local (D K : R) (q : ℚ) (hq : q ≠ 0) (hq1 : q ≠ 1)
    (hK : K = D - D*D) (hD : D*K = q • K) :
    let E := (q*(1-q))⁻¹ • K
    let F := D - q • E
    E*E = E ∧ F*F = F ∧ E*F = 0 ∧ F*E = 0 := by
  let E := (q*(1-q))⁻¹ • K
  have hn : q*(1-q) ≠ 0 := mul_ne_zero hq (sub_ne_zero.mpr (Ne.symm hq1))
  have he : (q*(1-q)) • E = K := by
    dsimp [E]
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  have he' : D*E = q • E := by
    dsimp [E]
    rw [mul_smul_comm,hD,smul_comm]
  have he'' : E*D = q • E := by
    have hh : K*D = D*K := by rw [hK]; noncomm_ring
    dsimp [E]
    rw [smul_mul_assoc,hh,hD,smul_comm]
  have he2 : E*E = E := by
    apply cancel hn
    conv_lhs => rw [← smul_mul_assoc,he,hK,sub_mul,mul_assoc,he',mul_smul_comm,he']
    module
  change E*E = E ∧ (D - q • E)*(D - q • E) = D - q • E ∧
    E*(D - q • E) = 0 ∧ (D - q • E)*E = 0
  refine ⟨he2, ?_, ?_, ?_⟩
  · have hh : D*D = D - (q*(1-q)) • E := by rw [he,hK]; abel
    rw [sub_mul,mul_sub,mul_sub,hh,mul_smul_comm q D E,smul_mul_assoc q E D,
        smul_mul_assoc q E (q • E),mul_smul_comm q E E,he',he'',he2]
    module
  · rw [mul_sub,mul_smul_comm,he'',he2,sub_self]
  · rw [sub_mul,smul_mul_assoc,he',he2,sub_self]

theorem split_compressions (P : I → R) (D : J → R) (C : R)
    (hn : 2 < Fintype.card J)
    (hs : ∑ i, P i = 1) (hi : ∀ i, P i*P i = P i)
    (hd : ∀ j i, P i*D j = D j*P i) (hc : ∀ i, P i*C*P i = 0)
    (ht : ∑ j, D j = 1)
    (hid : ∀ j, (D j + C)*(D j + C) = D j + C) :
    let q := (Fintype.card J : ℚ)⁻¹
    ∃ E : R, ∃ F : J → R,
      E*E = E ∧ (∀ j, F j*F j = F j) ∧
      (∀ j, E*F j = 0 ∧ F j*E = 0) ∧ (∀ j, D j = F j + q • E) := by
  let q := (Fintype.card J : ℚ)⁻¹
  let K := ∑ i, P i*(C*C)*P i
  let E := (q*(1-q))⁻¹ • K
  let F := fun j => D j - q • E
  have hN : 2 < (Fintype.card J : ℚ) := by exact_mod_cast hn
  have hq : q ≠ 0 := inv_ne_zero (by linarith)
  have hq1 : q ≠ 1 := by unfold q; rw [Ne,inv_eq_one]; linarith
  have hall : ∀ j, E*E = E ∧ F j*F j = F j ∧ E*F j = 0 ∧ F j*E = 0 := by
    intro j
    have hdj : D j*C = q • C := (central_compression P D C hn hs hi hd hc ht hid j).1
    apply split_local (D j) K q hq hq1
    · exact (shared_defect P (D j) C hs hi (hd j) hc (hid j)).symm
    · unfold K
      rw [mul_sum,smul_sum]
      apply Fintype.sum_congr
      intro i
      rw [← mul_assoc, ← mul_assoc, ← hd j i,mul_assoc (P i) (D j),← mul_assoc (D j),
        hdj, smul_mul_assoc,mul_smul_comm,smul_mul_assoc]
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card J)
  exact ⟨E,F,(hall j).1,fun k => (hall k).2.1, fun k => (hall k).2.2,
    fun k => (sub_add_cancel _ _).symm⟩

#print axioms central_compression
#print axioms split_compressions


/-! Entering the abstract splitting directly from the Gram projections.
The input is the family of column projections after removing phases. -/

omit [Algebra ℚ R] in
private theorem corners (P : I → R) (T : R)
    (hp : ∀ i i', i ≠ i' → P i * P i' = 0)
    (hi : ∀ i, P i * P i = P i) (i : I) :
    P i * (∑ k, P k*T*P k) = P i*T*P i ∧
    (∑ k, P k*T*P k) * P i = P i*T*P i := by
  classical
  constructor
  · rw [mul_sum, sum_eq_single i]
    · rw [← mul_assoc,← mul_assoc,hi i]
    · intro k _ hk
      rw [← mul_assoc,← mul_assoc,hp _ _ (Ne.symm hk),zero_mul,zero_mul]
    · simp
  · rw [sum_mul, sum_eq_single i]
    · rw [mul_assoc,hi i]
    · intro k _ hk
      rw [mul_assoc,hp _ _ hk,mul_zero]
    · simp

/-- Each compression of the dephased Gram projections consists of an
idempotent, plus 1/b times an idempotent independent of the column class.
The family Q need not be pairwise orthogonal. -/
theorem classify_gram (P : I → R) (Q : J → R)
    (hn : 2 < Fintype.card J)
    (hs : ∑ i, P i = 1) (hi : ∀ i, P i*P i = P i)
    (hp : ∀ i i', i ≠ i' → P i * P i' = 0)
    (hq : ∀ j, Q j * Q j = Q j)
    (hd : ∀ i, ∑ j, P i * Q j * P i = P i)
    (hoff : ∀ i i', i ≠ i' → ∀ j k, P i * Q j * P i' = P i * Q k * P i')
    (i : I) :
    ∃ E : R, ∃ F : J → R,
      E*E = E ∧ (∀ j, F j*F j = F j) ∧
      (∀ j, E*F j = 0 ∧ F j*E = 0) ∧
      (∀ j, P i * Q j * P i = F j + (Fintype.card J : ℚ)⁻¹ • E) := by
  classical
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card J)
  let D : J → R := fun j => ∑ k, P k * Q j * P k
  let C := Q j₀ - D j₀
  have hl : ∀ j t, P t * D j = P t * Q j * P t :=
    fun j t => (corners P (Q j) hp hi t).1
  have hr : ∀ j t, D j * P t = P t * Q j * P t :=
    fun j t => (corners P (Q j) hp hi t).2
  have hcd : ∀ j t, P t * D j = D j * P t :=
    fun j t => (hl j t).trans (hr j t).symm
  have hc : ∀ t, P t*C*P t = 0 := by
    intro t
    unfold C
    rw [mul_sub,sub_mul,hl, mul_assoc (P t * Q j₀),hi,sub_self]
  have hs' : ∑ j, D j = 1 := by
    unfold D
    rw [sum_comm]
    simp only [hd,hs]
  have heq : ∀ j, D j + C = Q j := by
    intro j
    have eq : Q j - D j = C := by
      calc
        _ = (∑ k, P k) * (Q j - D j) * (∑ t, P t) := by rw [hs,one_mul,mul_one]
        _ = (∑ k, P k) * C * (∑ t, P t) := by
          simp only [sum_mul,mul_sum]
          apply Fintype.sum_congr
          intro k
          apply Fintype.sum_congr
          intro t
          unfold C
          rw [mul_sub,sub_mul,mul_sub,sub_mul,hl,hl]
          by_cases h : k = t
          · subst t
            rw [mul_assoc (P k * Q j),mul_assoc (P k * Q j₀),hi,sub_self,sub_self]
          · rw [mul_assoc (P t * Q j),mul_assoc (P t * Q j₀),hp _ _ (Ne.symm h),mul_zero,mul_zero,
              hoff _ _ (Ne.symm h) j j₀]
        _ = C := by rw [hs,one_mul,mul_one]
    rw [← eq]
    abel
  have hid : ∀ j, (D j + C)*(D j + C) = D j + C := by
    intro j
    rw [heq,hq]
  obtain ⟨E,F,hE,hF,hEF,hDF⟩ := split_compressions P D C hn hs hi hcd hc hs' hid
  let q := (Fintype.card J : ℚ)⁻¹
  have hN : 2 < (Fintype.card J : ℚ) := by exact_mod_cast hn
  have hq0 : q ≠ 0 := inv_ne_zero (by linarith)
  have hq1 : q ≠ 1 := by unfold q; rw [Ne,inv_eq_one]; linarith
  have hK : D j₀ - D j₀ * D j₀ = (q*(1-q)) • E := by
    have hd₀ : D j₀ = F j₀ + q • E := hDF j₀
    rw [hd₀,add_mul,mul_add,mul_add,hF,mul_smul_comm q (F j₀) E,
       smul_mul_assoc q E (F j₀),smul_mul_assoc q E (q • E),mul_smul_comm q E E,hE,
       (hEF j₀).1,(hEF j₀).2]
    module
  have hPE : P i * E = E * P i := by
    apply cancel (mul_ne_zero hq0 (sub_ne_zero.mpr (Ne.symm hq1)))
    rw [← mul_smul_comm,← smul_mul_assoc,← hK,mul_sub,sub_mul,
        ← mul_assoc (P i),hcd,mul_assoc (D j₀) (P i),hcd,mul_assoc]
  have hPF : ∀ j, P i * F j = F j * P i := by
    intro j
    have h := hcd j i
    rw [hDF,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hPE] at h
    exact add_right_cancel h
  refine ⟨P i * E, fun j => P i * F j, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc,mul_assoc (P i) E,← hPE,← mul_assoc,hi,mul_assoc,hE]
  · intro j
    rw [← mul_assoc,mul_assoc (P i) (F j),← hPF,← mul_assoc,hi,mul_assoc,hF]
  · intro j
    constructor
    · rw [← mul_assoc,mul_assoc (P i) E,← hPE,← mul_assoc,hi,mul_assoc,(hEF j).1,mul_zero]
    · rw [← mul_assoc,mul_assoc (P i) (F j),← hPF,← mul_assoc,hi,mul_assoc,(hEF j).2,mul_zero]
  · intro j
    rw [← hl,hDF,mul_add,mul_smul_comm]

#print axioms classify_gram



open scoped ComplexConjugate
open Matrix

private theorem perm_constant {M : Type*} [AddCommGroup M] [Module ℂ M]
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

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Start with one isometric block column per class. The vector spaces
of different columns may have different dimensions or be zero. The last
hypothesis is row orthogonality after every permutation of one scalar mask,
written out in output blocks. -/
theorem hadamard_compressions
    (Y : J → Type*) [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (W : ∀ j, Matrix X (Y j) ℂ)
    (P : I → Matrix X X ℂ) (H : I → J → ℂ)
    (hn : 2 < Fintype.card J)
    (hs : ∑ i, P i = 1) (hi : ∀ i, P i*P i = P i)
    (hp : ∀ i i', i ≠ i' → P i * P i' = 0)
    (hiso : ∀ j, (W j)ᴴ * W j = 1)
    (hunit : ∀ i j, H i j * conj (H i j) = 1)
    (hsep : ∀ i t, i ≠ t → ∃ j k, H i j * conj (H t j) ≠ H i k * conj (H t k))
    (hrows : ∀ i t (σ : Equiv.Perm J),
      ∑ j, (H i (σ j) * conj (H t (σ j))) •
        (P i * (W j * (W j)ᴴ) * P t) = P i * P t)
    (i : I) :
    ∃ E : Matrix X X ℂ, ∃ F : J → Matrix X X ℂ,
      E*E = E ∧ (∀ j, F j*F j = F j) ∧
      (∀ j, E*F j = 0 ∧ F j*E = 0) ∧
      (∀ j, P i * (W j * (W j)ᴴ) * P i =
        F j + (Fintype.card J : ℚ)⁻¹ • E) := by
  apply classify_gram P (fun j => W j * (W j)ᴴ) hn hs hi hp _ _ _ i
  · intro j
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (W j) (W j)ᴴ,hiso,Matrix.mul_one]
  · intro t
    have h := hrows t t (Equiv.refl J)
    simpa only [hunit,one_smul,hi] using h
  · intro t s hts
    apply perm_constant (fun j => H t j * conj (H s j))
    · intro σ
      exact (hrows t s σ).trans (hp t s hts)
    · exact hsep t s hts

#print axioms hadamard_compressions


private theorem nat_trace_complex (P : Matrix X X ℂ) (h : P*P = P) :
    ∃ d : ℕ, P.trace = (d : ℂ) := by
  have he : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul,h]
  refine ⟨Module.finrank ℂ (LinearMap.range P.toLin'), ?_⟩
  rw [← P.trace_toLin'_eq]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace

/-- Integral multiplicities obtained directly from the matrix hypotheses.
The trace input is the squared sum of the moduli in a normalized child
block. This is the bridge from mask rigidity to digit arithmetic. -/
theorem hadamard_integers
    (Y : J → Type*) [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (W : ∀ j, Matrix X (Y j) ℂ)
    (P : I → Matrix X X ℂ) (H : I → J → ℂ)
    (hn : 2 < Fintype.card J)
    (hs : ∑ i, P i = 1) (hi : ∀ i, P i*P i = P i)
    (hp : ∀ i i', i ≠ i' → P i * P i' = 0)
    (hiso : ∀ j, (W j)ᴴ * W j = 1)
    (hunit : ∀ i j, H i j * conj (H i j) = 1)
    (hsep : ∀ i t, i ≠ t → ∃ j k, H i j * conj (H t j) ≠ H i k * conj (H t k))
    (hrows : ∀ i t (σ : Equiv.Perm J),
      ∑ j, (H i (σ j) * conj (H t (σ j))) •
        (P i * (W j * (W j)ᴴ) * P t) = P i * P t)

    (i : I) (m a : ℕ) (b : J → ℕ) (hm : m ≠ 0)
    (htr : ∀ j, (P i * (W j * (W j)ᴴ) * P i).trace = (a:ℂ) * b j / m) :
    ∃ d : ℕ, ∀ j, ∃ r : ℕ,
       Fintype.card J * (a * b j) = m * (Fintype.card J * r + d) := by
  obtain ⟨E,F,he,hf,_,hsplit⟩ := hadamard_compressions Y W P H hn hs hi hp
    hiso hunit hsep hrows i
  obtain ⟨d,hd⟩ := nat_trace_complex E he
  refine ⟨d, ?_⟩
  intro j
  obtain ⟨r,hr⟩ := nat_trace_complex _ (hf j)
  refine ⟨r, ?_⟩
  have h := htr j
  rw [hsplit,Matrix.trace_add,Matrix.trace_smul (Fintype.card J : ℚ)⁻¹ E,
    hd,hr,← Rat.cast_smul_eq_qsmul ℂ _ (d:ℂ),smul_eq_mul,Rat.cast_inv,Rat.cast_natCast] at h
  have hp' : (Fintype.card J:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hz : (Fintype.card J:ℂ) * (a*b j : ℂ) = (m:ℂ) * ((Fintype.card J:ℂ)*r+d) := by
    field_simp at h
    linear_combination -h
  exact_mod_cast hz

#print axioms hadamard_integers

end Fuglede

