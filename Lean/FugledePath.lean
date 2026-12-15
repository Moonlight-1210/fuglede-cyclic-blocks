import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Finset
namespace Fuglede.Path

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The matrix of a single transition, in the common Hilbert space. In
the application P and Q are the two child partitions at opposite depths.
No commutation of these two child partitions is required. -/
def step (P : I → R) (Q : J → R) (z : I → J → K) : R :=
  ∑ i, ∑ j, z i j • (P i * Q j)

/-- Fix one output child and one input leaf. -/
theorem step_entry (P : I → R) (Q : J → R) (z : I → J → K)
    (x : I) (y : J) (F : R)
    (hp : ∀ i, P x * P i = if x = i then P x else 0)
    (hq : ∀ j, Q j * F = if y = j then F else 0) :
    P x * step P Q z * F = z x y • (P x * F) := by
  unfold step
  simp only [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc (P x),
    hp,ite_mul,zero_mul,smul_ite,smul_zero]
  simp only [mul_assoc (P x),hq,mul_ite,mul_zero,smul_ite,smul_zero]
  simp

omit [DecidableEq J] in
/-- Multiplying from the output child on the left confines this step
to the corresponding output parent on the right. -/
theorem step_parent (P : I → R) (Q : J → R) (z : I → J → K)
    (x : I) (D : R)
    (hp : ∀ i, P x * P i = if x = i then P x else 0)
    (hd : P x*D = P x) (hcom : ∀ j, Q j*D = D*Q j) :
    P x * step P Q z * D = P x * step P Q z := by
  unfold step
  simp only [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc (P x),
    hp,ite_mul,zero_mul,smul_ite,smul_zero]
  simp only [mul_assoc (P x),hcom]
  simp only [← mul_assoc (P x) D,hd]

/-- The order is significant. New layers multiply on the left. -/
def chain (L : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => L n * chain L n

/-- At any depth each prescribed pair of leaves has a single sequence
of scalar multipliers, even if intermediate spaces have large rank. -/
theorem chain_entry (P : ℕ → I → R) (Q : ℕ → J → R)
    (z : ℕ → I → J → K) (x : ℕ → I) (y : ℕ → J) (F : R) (a : ℕ)
    (hp : ∀ k < a, ∀ i, P (k+1) (x (k+1)) * P (k+1) i =
      if x (k+1) = i then P (k+1) (x (k+1)) else 0)
    (hq : ∀ k < a, ∀ j, Q k j * F = if y k = j then F else 0)
    (hd : ∀ k < a, P (k+1) (x (k+1)) * P k (x k) = P (k+1) (x (k+1)))
    (hcom : ∀ k < a, ∀ j, Q k j * P k (x k) = P k (x k) * Q k j) :
    P a (x a) * chain (fun k => step (P (k+1)) (Q k) (z k)) a * F =
      (∏ k ∈ range a, z k (x (k+1)) (y k)) • (P a (x a) * F) := by
  induction a with
  | zero => simp [chain]
  | succ a ih =>
    have low : ∀ k < a, k < a+1 := fun k hk => Nat.lt_trans hk (Nat.lt_succ_self _)
    specialize ih (fun k hk => hp k (low k hk)) (fun k hk => hq k (low k hk))
      (fun k hk => hd k (low k hk)) (fun k hk => hcom k (low k hk))
    have hs := step_parent _ _ (z a) _ _ (hp a (Nat.lt_succ_self a))
      (hd a (Nat.lt_succ_self a)) (hcom a (Nat.lt_succ_self a))
    have he := step_entry _ _ (z a) _ _ _ (hp a (Nat.lt_succ_self a))
      (hq a (Nat.lt_succ_self a))
    rw [chain, ← mul_assoc,← hs, mul_assoc _ (P a (x a)), mul_assoc,
      ih, mul_smul_comm,← mul_assoc,hs,he,
      smul_smul,prod_range_succ]

#print axioms chain_entry

open Matrix
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Determinant of a finite ordered matrix product. -/
theorem chain_det (L : ℕ → Matrix X X K) (a : ℕ) :
    (chain L a).det = ∏ k ∈ range a, (L k).det := by
  induction a with
  | zero => simp [chain]
  | succ n ih => rw [chain,det_mul,ih,prod_range_succ,mul_comm]

/-- Exact entrywise mask identity for matrices at the leaves of two
nested partitions. Both leaf labellings may have repetitions. -/
theorem mask_formula (U : Matrix X X K)
    (P : ℕ → I → Matrix X X K) (Q : ℕ → J → Matrix X X K)
    (z : ℕ → I → J → K) (x : X → ℕ → I) (y : X → ℕ → J)
    (F : X → Matrix X X K) (a : ℕ)
    (hp : ∀ r k, k < a → ∀ i, P (k+1) (x r (k+1)) * P (k+1) i =
      if x r (k+1) = i then P (k+1) (x r (k+1)) else 0)
    (hq : ∀ s k, k < a → ∀ j, Q k j * F s = if y s k = j then F s else 0)
    (hd : ∀ r k, k < a → P (k+1) (x r (k+1)) * P k (x r k) = P (k+1) (x r (k+1)))
    (hcom : ∀ r k, k < a → ∀ j, Q k j * P k (x r k) = P k (x r k) * Q k j)
    (hout : ∀ r, P a (x r a) = diagonal (fun t => if x r a = x t a then 1 else 0))
    (hin : ∀ s, F s * U = U * diagonal (fun t => if y s 0 = y t 0 then 1 else 0)) :
    Matrix.of (fun r s => (∏ k ∈ range a, z k (x r (k+1)) (y s k)) * U r s) =
       chain (fun k => step (P (k+1)) (Q k) (z k)) a * U := by
  ext r s
  have h := chain_entry P Q z (x r) (y s) (F s) a (hp r) (hq s) (hd r) (hcom r)
  have hm := congrArg (fun T : Matrix X X K => (T * U) r s) h
  simp only [Matrix.smul_mul,Matrix.mul_assoc,hin s,hout r,Matrix.diagonal_mul,
    Matrix.smul_apply,smul_eq_mul,↓reduceIte,one_mul] at hm
  simp only [← Matrix.mul_assoc,Matrix.mul_diagonal,↓reduceIte,mul_one] at hm
  exact hm.symm

#print axioms chain_det
#print axioms mask_formula

theorem mask_determinant (U : Matrix X X K)
    (P : ℕ → I → Matrix X X K) (Q : ℕ → J → Matrix X X K)
    (z : ℕ → I → J → K) (x : X → ℕ → I) (y : X → ℕ → J)
    (F : X → Matrix X X K) (a : ℕ)
    (hp : ∀ r k, k < a → ∀ i, P (k+1) (x r (k+1)) * P (k+1) i =
      if x r (k+1) = i then P (k+1) (x r (k+1)) else 0)
    (hq : ∀ s k, k < a → ∀ j, Q k j * F s = if y s k = j then F s else 0)
    (hd : ∀ r k, k < a → P (k+1) (x r (k+1)) * P k (x r k) = P (k+1) (x r (k+1)))
    (hcom : ∀ r k, k < a → ∀ j, Q k j * P k (x r k) = P k (x r k) * Q k j)
    (hout : ∀ r, P a (x r a) = diagonal (fun t => if x r a = x t a then 1 else 0))
    (hin : ∀ s, F s * U = U * diagonal (fun t => if y s 0 = y t 0 then 1 else 0)) :
    (Matrix.of (fun r s => (∏ k ∈ range a, z k (x r (k+1)) (y s k)) * U r s)).det =
       (∏ k ∈ range a, (step (P (k+1)) (Q k) (z k)).det) * U.det := by
  rw [mask_formula U P Q z x y F a hp hq hd hcom hout hin,det_mul,chain_det]

#print axioms mask_determinant

end Fuglede.Path

